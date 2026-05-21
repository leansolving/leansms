/-
  LeanSMS - Symmetry-Breaking Soundness Proofs
  Proves that verified symmetry-breaking clauses are valid
-/

import LeanSMS.Core.SymBreakClause

namespace LeanSMS

open SymBreakClause

/-! ## Helper lemmas for PartialGraph.extendsTo -/

namespace PartialGraph

/-- Extract value from extendsTo when edge is defined -/
theorem extendsTo_some (P : PartialGraph n) (G : PropGraph n)
    (hext : P.extendsTo G) (i j : Fin n) (b : Bool)
    (h : P.edge i j = some b) : G.edge i j = b := by
  have := hext i j
  rw [h] at this
  exact this

/-- Corollary for true case -/
theorem extendsTo_true (P : PartialGraph n) (G : PropGraph n)
    (hext : P.extendsTo G) (i j : Fin n)
    (h : P.edge i j = some true) : G.edge i j = true :=
  P.extendsTo_some G hext i j true h

/-- Corollary for false case -/
theorem extendsTo_false (P : PartialGraph n) (G : PropGraph n)
    (hext : P.extendsTo G) (i j : Fin n)
    (h : P.edge i j = some false) : G.edge i j = false :=
  P.extendsTo_some G hext i j false h

end PartialGraph

/-! ## Key lemmas about partial graph extension -/

/-- When all literals are false, the partial graph agrees with G on mentioned edges.
    This is the key lemma connecting clause falsification to graph extension. -/
theorem SymBreakClause.toPartialWhenFalse_extends (c : SymBreakClause n) (G : PropGraph n)
    (hall : c.allFalse G) : c.toPartialWhenFalse.extendsTo G := by
  intro i j
  unfold toPartialWhenFalse
  simp only
  by_cases heq : i = j
  · simp [heq, G.irrefl]
  · simp only [heq, ↓reduceIte]
    by_cases hlt : i.val < j.val
    · simp only [hlt, ↓reduceIte]
      cases hfind : c.literals.find? (fun se => se.u == i ∧ se.v == j) with
      | none => trivial
      | some se =>
        simp only
        have hmem : se ∈ c.literals := List.mem_of_find?_eq_some hfind
        have hcond := List.find?_some hfind
        have hcond' := of_decide_eq_true hcond
        have hu : se.u = i := beq_iff_eq.mp hcond'.1
        have hv : se.v = j := beq_iff_eq.mp hcond'.2
        have hfalse := hall se hmem
        unfold SignedEdge.eval at hfalse
        simp only [beq_eq_false_iff_ne, ne_eq] at hfalse
        have hval : G.edge se.u se.v = !se.polarity := by
          cases hpol : se.polarity <;> simp_all
        rw [hu, hv] at hval
        exact hval
    · simp only [hlt, ↓reduceIte]
      cases hfind : c.literals.find? (fun se => se.u == j ∧ se.v == i) with
      | none => trivial
      | some se =>
        simp only
        have hmem : se ∈ c.literals := List.mem_of_find?_eq_some hfind
        have hcond := List.find?_some hfind
        have hcond' := of_decide_eq_true hcond
        have hu : se.u = j := beq_iff_eq.mp hcond'.1
        have hv : se.v = i := beq_iff_eq.mp hcond'.2
        have hfalse := hall se hmem
        unfold SignedEdge.eval at hfalse
        simp only [beq_eq_false_iff_ne, ne_eq] at hfalse
        have hval : G.edge se.u se.v = !se.polarity := by
          cases hpol : se.polarity <;> simp_all
        rw [hu, hv] at hval
        rw [G.symm]
        exact hval

/-! ## Lemmas about permuted partial graphs -/

/-- Permuting a partial graph and then checking extension commutes with permuting G -/
theorem PartialGraph.permute_extendsTo (P : PartialGraph n) (π : Equiv.Perm (Fin n))
    (G : PropGraph n) :
    (P.permute π).extendsTo (G.permute π) ↔ P.extendsTo G := by
  constructor
  · intro hext i j
    specialize hext (π i) (π j)
    simp only [PartialGraph.permute, PropGraph.permute] at hext
    simp only [Equiv.symm_apply_apply] at hext
    exact hext
  · intro hext i j
    simp only [PartialGraph.permute, PropGraph.permute]
    exact hext (π.symm i) (π.symm j)

/-! ## Core lemma: prefix agreement -/

/-- For self-mapped edges, G and π(G) always agree -/
theorem self_mapped_agrees (G : PropGraph n) (π : Equiv.Perm (Fin n)) (i j : Fin n)
    (h : PropGraph.isSelfMappedEdge π i j = true) :
    (G.permute π).edge i j = G.edge i j :=
  PropGraph.permute_edge_of_self_mapped G π i j h

/-- isSelfMappedEdge is symmetric: if π maps {i,j} to itself, so does π⁻¹ -/
theorem isSelfMappedEdge_symm (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    PropGraph.isSelfMappedEdge π i j = PropGraph.isSelfMappedEdge π.symm i j := by
  unfold PropGraph.isSelfMappedEdge
  simp only [Equiv.symm_symm]
  -- Goal: (π.symm i == i && π.symm j == j || π.symm i == j && π.symm j == i) =
  --       (π i == i && π j == j || π i == j && π j == i)
  -- Key: π.symm x = y ↔ x = π y, so π.symm i = i ↔ i = π i ↔ π i = i
  have aux1 : ∀ (a b : Fin n), (π.symm a == b) = (π b == a) := fun a b => Bool.eq_iff_iff.mpr
    ⟨fun h => by rw [beq_iff_eq] at h ⊢; rw [← h, Equiv.apply_symm_apply],
     fun h => by rw [beq_iff_eq] at h ⊢; rw [← h, Equiv.symm_apply_apply]⟩
  rw [aux1 i i, aux1 j j, aux1 i j, aux1 j i]
  -- Now goal is: (π i == i && π j == j || π j == i && π i == j) =
  --              (π i == i && π j == j || π i == j && π j == i)
  congr 1
  exact Bool.and_comm _ _

/-- If P and πP agree at (i,j) and G extends P, then G and π(G) agree at (i,j) -/
theorem defined_agrees (P : PartialGraph n) (π : Equiv.Perm (Fin n)) (G : PropGraph n)
    (hext : P.extendsTo G) (i j : Fin n)
    (a b : Bool) (hPij : P.edge i j = some a) (hπPij : (P.permute π).edge i j = some b)
    (hab : a = b) :
    (G.permute π).edge i j = G.edge i j := by
  have hGij : G.edge i j = a := P.extendsTo_some G hext i j a hPij
  have hπGij : (G.permute π).edge i j = b := by
    simp only [PropGraph.permute, PartialGraph.permute] at hπPij ⊢
    exact P.extendsTo_some G hext (π.symm i) (π.symm j) b hπPij
  rw [hGij, hπGij, hab]

/-! ## Main verification theorem -/

/-- Helper: extract information from successful verification -/
theorem verifyDominationFull_success (c : SymBreakClause n) (hverify : c.verifyDominationFull = true) :
    c.literals ≠ [] ∧
    ∃ i j, firstDefinedDiff c.toPartialWhenFalse (c.toPartialWhenFalse.permute c.permutation.symm) = some (i, j) ∧
      verifyPrefix c.permutation c.toPartialWhenFalse
        (c.toPartialWhenFalse.permute c.permutation.symm) (i, j) = true ∧
      c.toPartialWhenFalse.edge i j = some true ∧
      (c.toPartialWhenFalse.permute c.permutation.symm).edge i j = some false := by
  unfold verifyDominationFull at hverify
  -- Extract that literals is nonempty
  have hne : c.literals.isEmpty = false := by
    by_contra h
    push_neg at h
    simp only [Bool.not_eq_false] at h
    simp only [h, ↓reduceIte] at hverify
    exact absurd hverify Bool.false_ne_true
  simp only [hne, ↓reduceIte, Bool.false_eq_true] at hverify
  constructor
  · intro heq
    simp only [heq, List.isEmpty_nil] at hne
    exact absurd hne.symm Bool.false_ne_true
  · set P := c.toPartialWhenFalse
    set π := c.permutation
    set πP := P.permute π.symm
    cases hfirst : firstDefinedDiff P πP with
    | none =>
      simp only [hfirst] at hverify
      exact absurd hverify Bool.false_ne_true
    | some p =>
      obtain ⟨i, j⟩ := p
      simp only [hfirst, Bool.and_eq_true, beq_iff_eq] at hverify
      exact ⟨i, j, rfl, hverify.1.1, hverify.1.2, hverify.2⟩

/-- All edges in allEdgesLex have i < j -/
theorem allEdgesLex_lt (n : Nat) : ∀ e ∈ allEdgesLex n, e.1 < e.2 := by
  intro ⟨i, j⟩ hmem
  unfold allEdgesLex at hmem
  rw [List.mem_flatten] at hmem
  obtain ⟨row, hrow_mem, hij_mem⟩ := hmem
  rw [List.mem_map] at hrow_mem
  obtain ⟨i', _, hrow_eq⟩ := hrow_mem
  subst hrow_eq
  rw [List.mem_map] at hij_mem
  obtain ⟨j', hj'_mem, hij_eq⟩ := hij_mem
  simp only [Prod.mk.injEq] at hij_eq
  obtain ⟨rfl, rfl⟩ := hij_eq
  rw [List.mem_filter] at hj'_mem
  exact of_decide_eq_true hj'_mem.2

/-- If firstDefinedDiff returns some (i,j), then (i,j) is in allEdgesLex -/
theorem firstDefinedDiff_mem (P Q : PartialGraph n) (i j : Fin n)
    (h : firstDefinedDiff P Q = some (i, j)) : (i, j) ∈ allEdgesLex n := by
  unfold firstDefinedDiff at h
  exact List.mem_of_find?_eq_some h

/-- Helper: find? returns element when it's first to satisfy the predicate -/
private theorem List.find?_eq_some_of_mem_and_first {α : Type*} [DecidableEq α]
    (L : List α) (p : α → Bool) (x : α)
    (hmem : x ∈ L) (hpx : p x = true)
    (hbefore : ∀ y ∈ L.takeWhile (· != x), p y = false) :
    L.find? p = some x := by
  induction L with
  | nil => simp at hmem
  | cons hd tl ih =>
    rw [List.find?_cons]
    by_cases heq : hd = x
    · subst heq
      simp [hpx]
    · have hne : hd != x := bne_iff_ne.mpr heq
      have htw : (hd :: tl).takeWhile (· != x) = hd :: tl.takeWhile (· != x) := by
        simp only [List.takeWhile_cons, hne, ↓reduceIte]
      have hphd : p hd = false := by
        apply hbefore
        rw [htw]
        simp
      simp only [hphd]
      apply ih
      · simp only [List.mem_cons] at hmem
        cases hmem with
        | inl h => exact absurd h.symm heq
        | inr h => exact h
      · intro y hy
        apply hbefore
        rw [htw]
        simp [hy]

/-- Helper: if find? returns x and y satisfies predicate, x is at or before y -/
private theorem List.find?_le_any_solution {α : Type*} [DecidableEq α]
    (L : List α) (p : α → Bool) (x y : α)
    (hfind : L.find? p = some x) (hmem : y ∈ L) (hpy : p y = true) :
    x ∈ L.takeWhile (· != y) ∨ x = y := by
  induction L with
  | nil => simp at hfind
  | cons hd tl ih =>
    simp only [List.find?_cons] at hfind
    by_cases hp_hd : p hd
    · -- hd satisfies p, so x = hd
      have : some hd = some x := by simp only [hp_hd] at hfind; exact hfind
      injection this with this
      subst this
      by_cases heq : hd = y
      · right; exact heq
      · left
        simp [bne_iff_ne, heq]
    · -- hd doesn't satisfy p
      have : List.find? p tl = some x := by simp only [hp_hd] at hfind; exact hfind
      simp only [List.mem_cons] at hmem
      cases hmem
      · subst_vars; simp [hpy] at hp_hd
      · by_cases heq : hd = y
        · subst heq; simp [hpy] at hp_hd
        · have := ih this ‹y ∈ tl›
          cases this
          · left
            simp [bne_iff_ne, heq, List.mem_cons]
            right; assumption
          · right; assumption

/-- Auxiliary lemma: prefix condition means πG never exceeds G before indicator.
    Uses SMS convention: compares G with G.permute(π.symm). -/
private theorem prefix_no_exceed (π : Equiv.Perm (Fin n)) (P : PartialGraph n) (G : PropGraph n)
    (hext : P.extendsTo G) (i j : Fin n)
    (hprefix : verifyPrefix π P (P.permute π.symm) (i, j) = true) :
    ∀ k l, (k, l) ∈ (allEdgesLex n).takeWhile (· != (i, j)) →
      ¬((G.permute π.symm).edge k l = true ∧ G.edge k l = false) := by
  intro k l hkl ⟨hπG, hG⟩
  set πP := P.permute π.symm
  unfold verifyPrefix at hprefix
  rw [List.all_eq_true] at hprefix
  have hcond := hprefix (k, l) hkl
  cases hPkl : P.edge k l with
  | none =>
    cases hπPkl : πP.edge k l with
    | none =>
      -- Both free and self-mapped: πG = G (contradiction)
      -- verifyPrefix passes π to isSelfMappedEdge, which checks {π.symm k, π.symm l} = {k,l}
      -- By isSelfMappedEdge_symm, this equals isSelfMappedEdge π.symm k l
      simp only [hPkl, hπPkl] at hcond
      have hcond' : PropGraph.isSelfMappedEdge π.symm k l = true := by
        rw [← isSelfMappedEdge_symm]; exact hcond
      have heq := self_mapped_agrees G π.symm k l hcond'
      rw [heq] at hπG; simp [hG] at hπG
    | some b =>
      simp only [hPkl, hπPkl] at hcond
      cases b with
      | false =>
        -- πP = false implies πG = false (contradicts hπG = true)
        have : (G.permute π.symm).edge k l = false := by
          simp only [PropGraph.permute]
          exact P.extendsTo_false G hext (π.symm.symm k) (π.symm.symm l) (by simp [Equiv.symm_symm]; exact hπPkl)
        simp [this] at hπG
      | true =>
        -- P = none, πP = true: verifyPrefix rejects (catch-all false)
        simp at hcond
  | some a =>
    simp only [hPkl] at hcond
    cases a with
    | true =>
      -- P = true means G = true (contradicts hG = false)
      have : G.edge k l = true := P.extendsTo_true G hext k l hPkl
      simp [this] at hG
    | false =>
      cases hπPkl : πP.edge k l with
      | some b =>
        simp only [hπPkl] at hcond
        cases b with
        | false =>
          -- P = false and πP = false: both accepted by verifyPrefix
          -- G = false and πG = false (both from extensions)
          have hG_false : G.edge k l = false := P.extendsTo_false G hext k l hPkl
          have hπG_false : (G.permute π.symm).edge k l = false := by
            simp only [PropGraph.permute]
            exact P.extendsTo_false G hext (π.symm.symm k) (π.symm.symm l) (by simp [Equiv.symm_symm]; exact hπPkl)
          simp [hπG_false] at hπG
        | true =>
          -- P = false, πP = true: unsafe, verifyPrefix rejects
          simp at hcond
      | none =>
        -- P = false, πP = none: check verifyPrefix logic
        -- The match evaluates: some false, none -> falls to catch-all -> false
        -- But hcond says it's true, which is false = true, contradiction
        simp only [hπPkl] at hcond
        -- hcond : false = true, contradiction
        contradiction

/-- Core lemma: witness position with prefix guarantee proves lexLt directly.
    Uses SMS convention: compares G with G.permute(π.symm). -/
theorem lexLt_from_witness (c : SymBreakClause n) (G : PropGraph n)
    (hall : c.allFalse G) (i j : Fin n)
    (hfirst : firstDefinedDiff c.toPartialWhenFalse (c.toPartialWhenFalse.permute c.permutation.symm) = some (i, j))
    (hprefix : verifyPrefix c.permutation c.toPartialWhenFalse
               (c.toPartialWhenFalse.permute c.permutation.symm) (i, j) = true)
    (hPij : c.toPartialWhenFalse.edge i j = some true)
    (hπPij : (c.toPartialWhenFalse.permute c.permutation.symm).edge i j = some false) :
    (G.permute c.permutation.symm).lexLt G := by
  set P := c.toPartialWhenFalse; set π := c.permutation; set πG := G.permute π.symm
  have hext := c.toPartialWhenFalse_extends G hall

  -- Step 1: Values at indicator position (i,j)
  have hGij : G.edge i j = true := P.extendsTo_true G hext i j hPij
  have hπGij : πG.edge i j = false := by
    simp only [πG, PropGraph.permute]
    -- πG.edge i j = G.edge (π.symm.symm i) (π.symm.symm j) = G.edge (π i) (π j)
    -- Need: P.extendsTo_false for P.permute(π.symm).edge i j = G.edge (π i) (π j)
    exact P.extendsTo_false G hext (π.symm.symm i) (π.symm.symm j) (by simp [Equiv.symm_symm]; exact hπPij)
  have hmem_ij : (i, j) ∈ allEdgesLex n := firstDefinedDiff_mem P (P.permute π.symm) i j hfirst

  -- Step 2: Define diff predicate and show (i,j) satisfies it
  let diffPred := fun e : Fin n × Fin n => πG.edge e.1 e.2 != G.edge e.1 e.2
  have hdiff_ij : diffPred (i, j) = true := by
    simp only [diffPred]
    rw [hGij, hπGij]
    rfl

  -- Step 3: Get actual first diff (k,l) - must exist since (i,j) differs
  obtain ⟨⟨k, l⟩, hfind⟩ : ∃ kl, (allEdgesLex n).find? diffPred = some kl := by
    by_contra h; push_neg at h
    have := List.find?_eq_none.mp (Option.eq_none_iff_forall_not_mem.mpr h)
    exact absurd hdiff_ij (this (i, j) hmem_ij)
  have hdiff_kl : πG.edge k l != G.edge k l := by
    simpa [diffPred, bne_iff_ne, ne_eq] using List.find?_some hfind

  -- Step 4: (k,l) is at or before (i,j) in lex order (KEY LEMMA)
  have hkl_pos_raw := List.find?_le_any_solution _ diffPred _ _ hfind hmem_ij hdiff_ij

  -- Step 5: Prove πG(k,l) = false ∧ G.edge k l = true by case analysis
  have hvals : πG.edge k l = false ∧ G.edge k l = true := by
    cases hkl_pos_raw with
    | inl hmem_before =>
      -- (k,l) is before (i,j), use prefix_no_exceed
      -- Convert BEq instances: the takeWhile predicates are equal
      have hmem_before' : (k, l) ∈ (allEdgesLex n).takeWhile (· != (i, j)) := by
        convert hmem_before
      have hno : ¬(πG.edge k l = true ∧ G.edge k l = false) :=
        prefix_no_exceed π P G hext i j hprefix k l hmem_before'
      -- Now eliminate cases
      cases hπGkl : πG.edge k l <;> cases hGkl : G.edge k l
      · rw [hπGkl, hGkl] at hdiff_kl; simp at hdiff_kl
      · -- πG = false, G = true: this is the good case!
        exact ⟨rfl, rfl⟩
      · exact absurd ⟨hπGkl, hGkl⟩ hno
      · rw [hπGkl, hGkl] at hdiff_kl; simp at hdiff_kl
    | inr heq =>
      -- (k,l) = (i,j), use witness values
      have : k = i ∧ l = j := Prod.ext_iff.mp heq
      rw [this.1, this.2]
      exact ⟨hπGij, hGij⟩

  -- Step 6: This is exactly lexLt
  unfold PropGraph.lexLt PropGraph.firstDiff
  rw [hfind]
  exact hvals

/-- If verifyDominationFull succeeds, the clause satisfies ValidForPerm -/
theorem SymBreakClause.verifyDominationFull_implies_valid (c : SymBreakClause n)
    (hverify : c.verifyDominationFull = true) : c.ValidForPerm := by
  obtain ⟨hnonempty, i, j, hfirst, hprefix, hPij, hπPij⟩ := verifyDominationFull_success c hverify
  constructor
  · -- WellFormed: clause is nonempty
    exact ⟨hnonempty⟩
  · -- domination_when_falsified: use lexLt_from_witness directly
    intro G hall
    exact lexLt_from_witness c G hall i j hfirst hprefix hPij hπPij

/-! ## Soundness theorems -/

/-- Form 1: Unsatisfied clause implies non-minimality (dominated by permutation).
    Uses SMS convention: π.symm(G) < G when clause is unsatisfied. -/
theorem SymBreakClause.unsatisfied_implies_dominated (c : SymBreakClause n) (G : PropGraph n)
    (hvalid : c.ValidForPerm)
    (hunsat : c.eval G = false) :
    (G.permute c.permutation.symm).lexLt G := by
  have hall := c.allFalse_iff_eval_false G |>.mpr hunsat
  exact hvalid.domination_when_falsified G hall

/-- Form 2: Lex-minimal graphs must satisfy the clause -/
theorem SymBreakClause.minimal_implies_satisfied (c : SymBreakClause n) (G : PropGraph n)
    (hvalid : c.ValidForPerm)
    (hmin : ∀ π, ¬(G.permute π).lexLt G) :
    c.eval G = true := by
  by_contra h
  push_neg at h
  have hunsat : c.eval G = false := Bool.eq_false_iff.mpr h
  have hdom := unsatisfied_implies_dominated c G hvalid hunsat
  exact hmin c.permutation.symm hdom

/-- Computational verification: if verifyDominationFull passes, clause is valid -/
theorem SymBreakClause.verified_implies_sound (c : SymBreakClause n)
    (hverify : c.verifyDominationFull = true) (G : PropGraph n)
    (hmin : ∀ π, ¬(G.permute π).lexLt G) :
    c.eval G = true :=
  minimal_implies_satisfied c G (verifyDominationFull_implies_valid c hverify) hmin

end LeanSMS
