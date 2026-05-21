/-
  LeanSMS - Lexicographic Ordering
  Lexicographic ordering on PropGraph matching SMS convention
-/

import LeanSMS.Core.GraphPerm
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Fintype.Perm

namespace LeanSMS

/-! ## Edge position in lex order (0-indexed) -/

/-- Edge position in lex order (0-indexed).
    For n-vertex graph, edges are ordered: (0,1), (0,2), ..., (0,n-1), (1,2), ... -/
def edgeLexPos (n : Nat) (i j : Fin n) (_h : i < j) : Nat :=
  i.val * (2 * n - i.val - 1) / 2 + (j.val - i.val - 1)

/-! ## Verification tests for edge positions -/

-- Test n=5 (should match PropVar.edgeVarIndex minus 1)
#guard edgeLexPos 5 ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) == 0  -- e_{0,1}
#guard edgeLexPos 5 ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) == 1  -- e_{0,2}
#guard edgeLexPos 5 ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide) == 2  -- e_{0,3}
#guard edgeLexPos 5 ⟨0, by decide⟩ ⟨4, by decide⟩ (by decide) == 3  -- e_{0,4}
#guard edgeLexPos 5 ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) == 4  -- e_{1,2}
#guard edgeLexPos 5 ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide) == 5  -- e_{1,3}
#guard edgeLexPos 5 ⟨1, by decide⟩ ⟨4, by decide⟩ (by decide) == 6  -- e_{1,4}
#guard edgeLexPos 5 ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) == 7  -- e_{2,3}
#guard edgeLexPos 5 ⟨2, by decide⟩ ⟨4, by decide⟩ (by decide) == 8  -- e_{2,4}
#guard edgeLexPos 5 ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide) == 9  -- e_{3,4}

-- Cross-check: edgeLexPos == PropVar.edgeVarIndex (both 0-indexed now)
#guard edgeLexPos 5 ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) ==
  PropVar.edgeVarIndex 5 ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
#guard edgeLexPos 5 ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) ==
  PropVar.edgeVarIndex 5 ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide)

/-! ## All edges in lex order -/

/-- Generate all edges (i, j) with i < j in lex order (row-major upper triangle) -/
def allEdgesLex (n : Nat) : List (Fin n × Fin n) :=
  List.flatten <| (List.finRange n).map fun i =>
    ((List.finRange n).filter (i < ·)).map fun j => (i, j)

-- Test: all edges for n=4
#guard (allEdgesLex 4).length == 6
#guard (allEdgesLex 4).map (fun (i, j) => (i.val, j.val)) ==
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

namespace PropGraph

/-! ## First differing edge -/

/-- Find first edge where two graphs differ, in lex order -/
def firstDiff (G H : PropGraph n) : Option (Fin n × Fin n) :=
  (allEdgesLex n).find? fun (i, j) => G.edge i j != H.edge i j

/-- Lexicographic strict ordering: G <_lex H iff at first differing edge,
    G has 0 (absent) and H has 1 (present) -/
def lexLt (G H : PropGraph n) : Prop :=
  match G.firstDiff H with
  | none => False  -- identical graphs
  | some (i, j) => G.edge i j = false ∧ H.edge i j = true

/-- Decidable instance for lexLt -/
instance : Decidable (lexLt G H) := by
  unfold lexLt
  cases G.firstDiff H with
  | none => exact instDecidableFalse
  | some p => exact inferInstance

/-- Lexicographic less-than-or-equal -/
def lexLe (G H : PropGraph n) : Prop :=
  G = H ∨ G.lexLt H

/-- A graph is lexicographically minimal if no permutation produces a lex-smaller graph -/
def isLexMinimal (G : PropGraph n) : Prop :=
  ∀ π : Equiv.Perm (Fin n), ¬(G.permute π).lexLt G

/-! ## Basic properties -/

/-- firstDiff is symmetric w.r.t. arguments (finds same edge) -/
lemma firstDiff_symm (G H : PropGraph n) :
    G.firstDiff H = H.firstDiff G := by
  unfold firstDiff
  congr 1
  ext ⟨i, j⟩
  simp only [bne_comm]

/-- Elements before the find? result don't satisfy the predicate -/
private lemma find?_before_neg {α : Type} [BEq α] [LawfulBEq α] (p : α → Bool) (l : List α) (x : α)
    (hfind : l.find? p = some x) (y : α) (hy : y ∈ l) (hlt : l.idxOf y < l.idxOf x) :
    p y = false := by
  induction l generalizing x y with
  | nil => simp at hy
  | cons hd tl ih =>
    simp only [List.find?_cons] at hfind
    split at hfind
    case h_1 hp =>
      simp only [Option.some.injEq] at hfind
      subst hfind
      simp only [List.idxOf_cons_self] at hlt
      omega
    case h_2 hp =>
      by_cases hyeq : y = hd
      · rw [hyeq]; exact hp
      · have hy' : y ∈ tl := by
          cases hy with
          | head => exact absurd rfl hyeq
          | tail _ h => exact h
        have hx_ne_hd : hd ≠ x := fun h => by
          rw [h] at hp
          exact absurd (List.find?_some hfind) (by simp [hp])
        have hyeq' : hd ≠ y := fun h => hyeq h.symm
        simp only [List.idxOf_cons] at hlt
        have hy_beq : (hd == y) = false := beq_eq_false_iff_ne.mpr hyeq'
        have hx_beq : (hd == x) = false := beq_eq_false_iff_ne.mpr hx_ne_hd
        simp only [hy_beq, hx_beq, cond_false] at hlt
        have hlt' : tl.idxOf y < tl.idxOf x := Nat.lt_of_succ_lt_succ hlt
        exact ih x hfind y hy' hlt'

/-- Graphs agree on edges that come before the first differing edge -/
private lemma firstDiff_agree_before (G H : PropGraph n) (i j : Fin n)
    (hfind : G.firstDiff H = some (i, j)) (a b : Fin n)
    (hmem : (a, b) ∈ allEdgesLex n)
    (hlt : (allEdgesLex n).idxOf (a, b) < (allEdgesLex n).idxOf (i, j)) :
    G.edge a b = H.edge a b := by
  unfold firstDiff at hfind
  have hpred : (fun (p : Fin n × Fin n) => G.edge p.1 p.2 != H.edge p.1 p.2) (a, b) = false :=
    find?_before_neg _ _ (i, j) hfind (a, b) hmem hlt
  simp only [bne_eq_false_iff_eq] at hpred
  exact hpred

/-- BEq instances for Fin n × Fin n are equal -/
private lemma beq_prod_fin_eq (n : Nat) :
    @instBEqProd (Fin n) (Fin n) _ _ = @instBEqOfDecidableEq (Fin n × Fin n) _ := by
  ext a b
  cases a; cases b
  simp only [instBEqProd, instBEqOfDecidableEq, beq_eq_decide]

/-- idxOf with instBEqProd equals idxOf with instBEqOfDecidableEq for Fin n × Fin n -/
private lemma idxOf_prod_eq (x : Fin n × Fin n) (l : List (Fin n × Fin n)) :
    @List.idxOf _ instBEqProd x l = @List.idxOf _ instBEqOfDecidableEq x l := by
  simp only [beq_prod_fin_eq]

/-- Helper: elements with equal indices in a list with membership are equal -/
private lemma idx_eq_of_mem_of_idx_eq
    {l : List (Fin n × Fin n)} {x y : Fin n × Fin n} (hx : x ∈ l) (hy : y ∈ l)
    (h : @List.idxOf _ instBEqProd x l = @List.idxOf _ instBEqProd y l) : x = y := by
  have h' : @List.idxOf _ instBEqOfDecidableEq x l = @List.idxOf _ instBEqOfDecidableEq y l := by
    rw [← idxOf_prod_eq, ← idxOf_prod_eq]; exact h
  have hx_lt : @List.idxOf _ instBEqOfDecidableEq x l < l.length := by
    rw [← idxOf_prod_eq]; exact List.idxOf_lt_length_of_mem hx
  have hy_lt : @List.idxOf _ instBEqOfDecidableEq y l < l.length := by
    rw [← idxOf_prod_eq]; exact List.idxOf_lt_length_of_mem hy
  have hgetx : l[@List.idxOf _ instBEqOfDecidableEq x l]'hx_lt = x := List.getElem_idxOf hx_lt
  have hgety : l[@List.idxOf _ instBEqOfDecidableEq y l]'hy_lt = y := List.getElem_idxOf hy_lt
  have heq : l[@List.idxOf _ instBEqOfDecidableEq x l]'hx_lt =
             l[@List.idxOf _ instBEqOfDecidableEq y l]'(h' ▸ hx_lt) := by congr 1
  rw [hgetx] at heq
  convert heq.trans hgety using 1

/-- If graphs are equal, firstDiff returns none -/
lemma firstDiff_eq_none_of_eq (G H : PropGraph n) (heq : G = H) :
    G.firstDiff H = none := by
  subst heq
  unfold firstDiff
  simp only [bne_self_eq_false, List.find?_eq_none]
  intro _ _
  decide

/-- Lex ordering is irreflexive -/
lemma lexLt_irrefl (G : PropGraph n) : ¬G.lexLt G := by
  unfold lexLt
  have h := G.firstDiff_eq_none_of_eq G rfl
  simp [h]

/-- Lex ordering is asymmetric -/
lemma lexLt_asymm (G H : PropGraph n) : G.lexLt H → ¬H.lexLt G := by
  intro hGH hHG
  unfold lexLt at hGH hHG
  have hsym : G.firstDiff H = H.firstDiff G := firstDiff_symm G H
  cases hd : G.firstDiff H with
  | none =>
    simp only [hd] at hGH
  | some p =>
    simp only [hd, hsym.symm] at hGH hHG
    obtain ⟨hG, hH⟩ := hGH
    obtain ⟨hH', hG'⟩ := hHG
    rw [hG] at hG'
    exact Bool.false_ne_true hG'

/-- Lex ordering is a strict total order on PropGraph n (decidable) -/
lemma lexLt_trichotomous (G H : PropGraph n) :
    G.lexLt H ∨ G = H ∨ H.lexLt G := by
  unfold lexLt
  cases hd : G.firstDiff H with
  | none =>
    right; left
    ext i j
    unfold firstDiff at hd
    simp only [List.find?_eq_none] at hd
    by_cases hij : i < j
    · have hmem : (i, j) ∈ allEdgesLex n := by
        unfold allEdgesLex
        rw [List.mem_flatten]
        refine ⟨((List.finRange n).filter (i < ·)).map fun j' => (i, j'), ?_, ?_⟩
        · simp only [List.mem_map]
          exact ⟨i, List.mem_finRange i, rfl⟩
        · simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and,
                     decide_eq_true_eq]
          exact ⟨j, hij, rfl⟩
      specialize hd (i, j) hmem
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hd
      exact hd
    · by_cases hji : j < i
      · have hmem : (j, i) ∈ allEdgesLex n := by
          unfold allEdgesLex
          rw [List.mem_flatten]
          refine ⟨((List.finRange n).filter (j < ·)).map fun i' => (j, i'), ?_, ?_⟩
          · simp only [List.mem_map]
            exact ⟨j, List.mem_finRange j, rfl⟩
          · simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and,
                       decide_eq_true_eq]
            exact ⟨i, hji, rfl⟩
        specialize hd (j, i) hmem
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hd
        rw [G.symm, H.symm, hd]
      · have heq : i = j := by ext; omega
        subst heq
        rw [G.irrefl, H.irrefl]
  | some p =>
    obtain ⟨i, j⟩ := p
    simp only
    have hsym := firstDiff_symm G H
    rw [hd] at hsym
    unfold firstDiff at hd
    have hne : G.edge i j ≠ H.edge i j := by
      have := List.find?_some hd
      simp only [bne_iff_ne, ne_eq] at this
      exact this
    cases hGij : G.edge i j <;> cases hHij : H.edge i j
    · exfalso; exact hne (by rw [hGij, hHij])
    · left
      exact Bool.lt_iff.mp rfl
    · right; right
      simp only [firstDiff] at hsym ⊢
      rw [hsym.symm]
      exact ⟨hHij, hGij⟩
    · exfalso; exact hne (by rw [hGij, hHij])

/-- Lex ordering is transitive -/
lemma lexLt_trans (G H K : PropGraph n) : G.lexLt H → H.lexLt K → G.lexLt K := by
  intro hGH hHK

  have hGK_ne : G ≠ K := by
    intro heq
    subst heq
    exact lexLt_asymm H G hHK hGH

  by_contra hnotGK
  by_cases hKG : K.lexLt G
  · unfold lexLt at hGH hHK hKG hnotGK

    cases hdGH : G.firstDiff H with
    | none => simp only [hdGH] at hGH
    | some p1 =>
      cases hdHK : H.firstDiff K with
      | none => simp only [hdHK] at hHK
      | some p2 =>
        cases hdKG : K.firstDiff G with
        | none => simp only [hdKG] at hKG
        | some p3 =>
          obtain ⟨i1, j1⟩ := p1
          obtain ⟨i2, j2⟩ := p2
          obtain ⟨i3, j3⟩ := p3

          simp only [hdGH] at hGH
          simp only [hdHK] at hHK
          simp only [hdKG] at hKG

          obtain ⟨hG1_f, hH1_t⟩ := hGH
          obtain ⟨hH2_f, hK2_t⟩ := hHK
          obtain ⟨hK3_f, hG3_t⟩ := hKG

          have hmem1 : (i1, j1) ∈ allEdgesLex n := List.mem_of_find?_eq_some hdGH
          have hmem2 : (i2, j2) ∈ allEdgesLex n := List.mem_of_find?_eq_some hdHK
          have hmem3 : (i3, j3) ∈ allEdgesLex n := List.mem_of_find?_eq_some hdKG

          rcases Nat.lt_trichotomy ((allEdgesLex n).idxOf (i1, j1)) ((allEdgesLex n).idxOf (i2, j2)) with h12 | h12 | h12
          · have hHK_agree := firstDiff_agree_before H K i2 j2 hdHK i1 j1 hmem1 h12
            rcases Nat.lt_trichotomy ((allEdgesLex n).idxOf (i1, j1)) ((allEdgesLex n).idxOf (i3, j3)) with h13 | h13 | h13
            · have hKG_agree := firstDiff_agree_before K G i3 j3 hdKG i1 j1 hmem1 h13
              rw [hH1_t, hKG_agree, hG1_f] at hHK_agree
              exact Bool.false_ne_true hHK_agree.symm
            · have heq : (i1, j1) = (i3, j3) := idx_eq_of_mem_of_idx_eq hmem1 hmem3 h13
              simp only [Prod.mk.injEq] at heq
              rw [heq.1, heq.2, hG3_t] at hG1_f
              exact Bool.noConfusion hG1_f
            · have hGH_agree := firstDiff_agree_before G H i1 j1 hdGH i3 j3 hmem3 h13
              rcases Nat.lt_trichotomy ((allEdgesLex n).idxOf (i3, j3)) ((allEdgesLex n).idxOf (i2, j2)) with h32 | h32 | h32
              · have hHK_agree3 := firstDiff_agree_before H K i2 j2 hdHK i3 j3 hmem3 h32
                rw [hG3_t, hHK_agree3, hK3_f] at hGH_agree
                exact Bool.noConfusion hGH_agree
              · have heq : (i3, j3) = (i2, j2) := idx_eq_of_mem_of_idx_eq hmem3 hmem2 h32
                simp only [Prod.mk.injEq] at heq
                rw [heq.1, heq.2, hK2_t] at hK3_f
                exact Bool.noConfusion hK3_f
              · omega
          · have heq : (i1, j1) = (i2, j2) := idx_eq_of_mem_of_idx_eq hmem1 hmem2 h12
            simp only [Prod.mk.injEq] at heq
            rw [heq.1, heq.2, hH2_f] at hH1_t
            exact Bool.noConfusion hH1_t
          · have hGH_agree := firstDiff_agree_before G H i1 j1 hdGH i2 j2 hmem2 h12
            rcases Nat.lt_trichotomy ((allEdgesLex n).idxOf (i2, j2)) ((allEdgesLex n).idxOf (i3, j3)) with h23 | h23 | h23
            · have hKG_agree := firstDiff_agree_before K G i3 j3 hdKG i2 j2 hmem2 h23
              rw [hH2_f] at hGH_agree
              rw [hKG_agree.symm, hK2_t] at hGH_agree
              exact Bool.noConfusion hGH_agree.symm
            · have heq : (i2, j2) = (i3, j3) := idx_eq_of_mem_of_idx_eq hmem2 hmem3 h23
              simp only [Prod.mk.injEq] at heq
              rw [heq.1, heq.2, hK3_f] at hK2_t
              exact Bool.noConfusion hK2_t
            · have hGH_agree3 := firstDiff_agree_before G H i1 j1 hdGH i3 j3 hmem3 (Nat.lt_trans h23 h12)
              have hHK_agree3 := firstDiff_agree_before H K i2 j2 hdHK i3 j3 hmem3 h23
              rw [hG3_t, hHK_agree3, hK3_f] at hGH_agree3
              exact Bool.noConfusion hGH_agree3

  · have htri := lexLt_trichotomous G K
    cases htri with
    | inl hGK => exact hnotGK hGK
    | inr htri' =>
      cases htri' with
      | inl heq => exact hGK_ne heq
      | inr hKG' => exact hKG hKG'

end PropGraph

/-! ## DecidableEq and Preorder for PropGraph -/

/-- DecidableEq instance for PropGraph -/
instance propGraphDecidableEq (n : Nat) : DecidableEq (PropGraph n) := by
  intro G H
  have h : G = H ↔ G.edge = H.edge := by
    constructor
    · intro heq; rw [heq]
    · intro hedge; cases G; cases H; simp only [PropGraph.mk.injEq]; exact hedge
  rw [h]
  exact inferInstance

/-- Preorder instance for PropGraph based on lexLt -/
instance propGraphPreorder (n : Nat) : Preorder (PropGraph n) where
  le G H := G = H ∨ G.lexLt H
  lt := PropGraph.lexLt
  le_refl := fun G => Or.inl rfl
  le_trans := fun G H K hGH hHK => by
    cases hGH with
    | inl hGH => rw [hGH]; exact hHK
    | inr hGH =>
      cases hHK with
      | inl hHK => rw [← hHK]; exact Or.inr hGH
      | inr hHK => right; exact PropGraph.lexLt_trans G H K hGH hHK
  lt_iff_le_not_ge := fun G H => by
    constructor
    · intro hlt
      refine ⟨Or.inr hlt, ?_⟩
      intro hle
      cases hle with
      | inl heq =>
        rw [heq] at hlt
        exact PropGraph.lexLt_irrefl G hlt
      | inr hlt' => exact PropGraph.lexLt_asymm G H hlt hlt'
    · intro ⟨hle, hnle⟩
      cases hle with
      | inl heq => exfalso; apply hnle; rw [← heq]; left; rfl
      | inr hlt => exact hlt

end LeanSMS
