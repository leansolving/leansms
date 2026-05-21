/-  Trust model: LRAT + encoding completeness + symbreak soundness → graph non-existence. -/

import LeanSMS.Core.CNF
import LeanSMS.Core.LexOrder
import LeanSMS.Core.SymBreakClause
import LeanSMS.Core.Constraint
import LeanSMS.Verify.SymBreakSound
import LeanSMS.Encode.TriangleFreeProof
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Fintype.Perm

namespace LeanSMS

open Assignment

/-- Specification for a graph property encoding: the property, its isomorphism invariance,
    the CNF encoding, and a completeness proof (any graph with the property satisfies the CNF). -/
structure EncodingSpec (n : Nat) where
  property : SimpleGraph (Fin n) → Prop
  property_iso_invariant : ∀ {G H : SimpleGraph (Fin n)} (e : G ≃g H), property G ↔ property H
  encoding : CNF (PropVar n)
  complete : ∀ σ : Assignment n, property (PropGraph.fromAssignment σ).toSimpleGraph →
    ∃ σ', agreeOnEdges σ' σ ∧ CNF.eval σ' encoding = true

/-- A certificate of verified symmetry-breaking clauses from SMS. -/
structure SymBreakCertificate (n : Nat) where
  clauses : List (SymBreakClause n)
  all_verified : ∀ c ∈ clauses, c.verifyDominationFull = true

namespace SymBreakCertificate

/-- Convert symmetry-breaking clauses to a `PropVar` CNF (edge literals only). -/
def toPropCNF (cert : SymBreakCertificate n) : CNF (PropVar n) :=
  cert.clauses.map fun c =>
    c.literals.map fun se =>
      (PropVar.edge se.u se.v se.h, se.polarity)

theorem all_satisfied (cert : SymBreakCertificate n) (G : PropGraph n)
    (hmin : G.isLexMinimal) :
    ∀ c ∈ cert.clauses, c.eval G = true := by
  intro c hc
  exact SymBreakClause.verified_implies_sound c (cert.all_verified c hc) G hmin

end SymBreakCertificate

theorem SymBreakClause.eval_eq_of_edge_eq (c : SymBreakClause n)
    (G₁ G₂ : PropGraph n) (h : ∀ i j, G₁.edge i j = G₂.edge i j) :
    c.eval G₁ = c.eval G₂ := by
  unfold SymBreakClause.eval
  congr 1
  funext se
  unfold SignedEdge.eval
  rw [h]

theorem SymBreakClause.eval_agreeOnEdges (c : SymBreakClause n)
    (σ₁ σ₂ : Assignment n) (h : agreeOnEdges σ₁ σ₂) :
    c.eval (PropGraph.fromAssignment σ₁) = c.eval (PropGraph.fromAssignment σ₂) := by
  apply eval_eq_of_edge_eq
  intro i j
  show (PropGraph.fromAssignment σ₁).edge i j = (PropGraph.fromAssignment σ₂).edge i j
  simp only [PropGraph.fromAssignment]
  split_ifs with hij hji
  · exact h i j hij
  · exact h j i hji
  · rfl

/-- The orbit of `G` under all vertex permutations. -/
def PropGraph.orbit (G : PropGraph n) : Finset (PropGraph n) :=
  Finset.univ.image (G.permute ·)

lemma PropGraph.mem_orbit_self (G : PropGraph n) : G ∈ G.orbit := by
  simp only [PropGraph.orbit, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨Equiv.refl _, G.permute_refl⟩

lemma PropGraph.orbit_permute_mem (G H : PropGraph n) (hH : H ∈ G.orbit) (π : Equiv.Perm (Fin n)) :
    H.permute π ∈ G.orbit := by
  simp only [PropGraph.orbit, Finset.mem_image, Finset.mem_univ, true_and] at hH ⊢
  obtain ⟨σ, rfl⟩ := hH
  exact ⟨π * σ, G.permute_trans σ π⟩

def PropGraph.permute_iso (G : PropGraph n) (π : Equiv.Perm (Fin n)) :
    G.toSimpleGraph ≃g (G.permute π).toSimpleGraph := by
  refine ⟨π, ?_⟩
  intro v w
  simp only [PropGraph.toSimpleGraph, PropGraph.permute, Equiv.symm_apply_apply]

noncomputable def PropGraph.orbit_iso (G H : PropGraph n) (hH : H ∈ G.orbit) :
    G.toSimpleGraph ≃g H.toSimpleGraph := by
  simp only [PropGraph.orbit, Finset.mem_image, Finset.mem_univ, true_and] at hH
  have hspec := Classical.choose_spec hH
  rw [← hspec]
  exact G.permute_iso (Classical.choose hH)

def PropGraph.isMinInSet (S : Finset (PropGraph n)) (H : PropGraph n) : Prop :=
  H ∈ S ∧ ∀ K ∈ S, ¬K.lexLt H

/-- A non-empty finite set has a minimal element with respect to the preorder -/
lemma PropGraph.exists_min_in_orbit (G : PropGraph n) :
    ∃ H, H ∈ G.orbit ∧ ∀ K ∈ G.orbit, ¬K.lexLt H := by
  have hne : G.orbit.Nonempty := ⟨G, G.mem_orbit_self⟩
  obtain ⟨H, hH_min⟩ := Finset.exists_minimal hne
  use H
  constructor
  · exact hH_min.1
  · intro K hK_mem hlt
    have hle : K ≤ H := Or.inr hlt
    have hHleK : H ≤ K := hH_min.2 hK_mem hle
    cases hHleK with
    | inl heq => exact PropGraph.lexLt_irrefl K (heq ▸ hlt)
    | inr hlt' => exact PropGraph.lexLt_asymm K H hlt hlt'

/-- The minimal element of the orbit is lex-minimal -/
lemma PropGraph.orbit_min_isLexMinimal (G H : PropGraph n)
    (hH_mem : H ∈ G.orbit) (hH_min : ∀ K ∈ G.orbit, ¬K.lexLt H) :
    H.isLexMinimal := by
  intro π hlt
  have h_in_orbit : (H.permute π) ∈ G.orbit := G.orbit_permute_mem H hH_mem π
  exact hH_min (H.permute π) h_in_orbit hlt

/-- Any isomorphism-invariant property witnessed by some graph is also witnessed
    by a lex-minimal graph. This lets us apply symmetry-breaking to the witness. -/
theorem exists_lexMinimal_with_property (n : Nat) (P : SimpleGraph (Fin n) → Prop)
    (hP_iso : ∀ {G H : SimpleGraph (Fin n)} (e : G ≃g H), P G ↔ P H)
    (G : PropGraph n) (hP : P G.toSimpleGraph) :
    ∃ G' : PropGraph n, G'.isLexMinimal ∧ P G'.toSimpleGraph := by
  obtain ⟨G', hG'_mem, hG'_min⟩ := G.exists_min_in_orbit
  have hG'_lexMin : G'.isLexMinimal := G.orbit_min_isLexMinimal G' hG'_mem hG'_min
  have hG'_iso : G.toSimpleGraph ≃g G'.toSimpleGraph := G.orbit_iso G' hG'_mem
  have hG'_P : P G'.toSimpleGraph := (hP_iso hG'_iso).mp hP

  exact ⟨G', hG'_lexMin, hG'_P⟩

theorem SymBreakClause.eval_iff_cnf_eval (c : SymBreakClause n) (G : PropGraph n) :
    c.eval G = true ↔
    Clause.eval G.toAssignment (c.literals.map fun se => (PropVar.edge se.u se.v se.h, se.polarity)) = true := by
  unfold SymBreakClause.eval SignedEdge.eval Clause.eval PropGraph.toAssignment Literal.eval
  simp only [List.any_map, Function.comp_apply, List.any_eq_true, beq_iff_eq]

theorem SymBreakCertificate.toPropCNF_eval (cert : SymBreakCertificate n) (G : PropGraph n) :
    CNF.eval G.toAssignment cert.toPropCNF = true ↔
    ∀ c ∈ cert.clauses, c.eval G = true := by
  unfold toPropCNF CNF.eval
  simp only [List.all_map, List.all_eq_true, Function.comp_apply]
  constructor
  · intro hall c hc
    rw [SymBreakClause.eval_iff_cnf_eval]
    exact hall c hc
  · intro hall c hc
    rw [← SymBreakClause.eval_iff_cnf_eval]
    exact hall c hc

theorem CNF.eval_append (σ : α → Bool) (f1 f2 : CNF α) :
    CNF.eval σ (f1 ++ f2) = (CNF.eval σ f1 && CNF.eval σ f2) := by
  simp only [CNF.eval, List.all_append]

theorem CNF.eval_append_iff (σ : α → Bool) (f1 f2 : CNF α) :
    CNF.eval σ (f1 ++ f2) = true ↔ CNF.eval σ f1 = true ∧ CNF.eval σ f2 = true := by
  simp only [eval_append, Bool.and_eq_true]

private lemma even_n_mul_pred (n : Nat) : 2 ∣ n * (n - 1) := by
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · subst hk
    have h : (k + k) * (k + k - 1) = 2 * (k * (k + k - 1)) := by
      calc (k + k) * (k + k - 1) = 2 * k * (k + k - 1) := by ring
        _ = 2 * (k * (k + k - 1)) := by ring
    rw [h]
    exact dvd_mul_right 2 _
  · subst hk
    have hsub : 2 * k + 1 - 1 = 2 * k := by omega
    rw [hsub, Nat.mul_comm]
    have h : 2 * k * (2 * k + 1) = 2 * (k * (2 * k + 1)) := by ring
    rw [h]
    exact dvd_mul_right 2 _

private lemma n_sub2_mul_lt (n : Nat) (hn : n ≥ 2) : (n - 2) * (n + 1) < n * (n - 1) := by
  have key : (n - 2) * (n + 1) + 2 = n * (n - 1) := by
    have hsub : n - 2 + 1 = n - 1 := by omega
    calc (n - 2) * (n + 1) + 2
      _ = (n - 2) * n + (n - 2) + 2 := by rw [Nat.mul_add, Nat.mul_one]
      _ = (n - 2) * n + n := by omega
      _ = n * (n - 2) + n * 1 := by rw [Nat.mul_comm (n-2) n, Nat.mul_one]
      _ = n * ((n - 2) + 1) := by rw [← Nat.mul_add]
      _ = n * (n - 1) := by rw [hsub]
  omega

private lemma edgeIndex_sum_bound (n i : Nat) (hn : n ≥ 2) (hi : i ≤ n - 2) :
    i * (2 * n - i - 1) + 2 * (n - i - 2) ≤ (n - 2) * (n + 1) := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases Nat.lt_or_eq_of_le hi with
    | inl hi_lt =>
      have hi' : i ≤ m - 2 := by omega
      have hm : m ≥ 2 := by omega
      have ih' := ih hm hi'
      have f_step : i * (2 * (m + 1) - i - 1) + 2 * ((m + 1) - i - 2) =
                    i * (2 * m - i - 1) + 2 * (m - i - 2) + 2 * (i + 1) := by
        have h4 : m ≥ i + 2 := by omega
        have eq1 : 2 * (m + 1) - i - 1 = 2 * m + 1 - i := by omega
        have eq2 : (m + 1) - i - 2 = m - 1 - i := by omega
        have eq3 : 2 * m - i - 1 + 2 = 2 * m + 1 - i := by omega
        have eq4 : m - i - 2 + 1 = m - 1 - i := by omega
        calc i * (2 * (m + 1) - i - 1) + 2 * ((m + 1) - i - 2)
          _ = i * (2 * m + 1 - i) + 2 * (m - 1 - i) := by rw [eq1, eq2]
          _ = i * (2 * m - i - 1 + 2) + 2 * (m - i - 2 + 1) := by rw [← eq3, ← eq4]
          _ = i * (2 * m - i - 1) + i * 2 + 2 * (m - i - 2) + 2 := by ring
          _ = i * (2 * m - i - 1) + 2 * (m - i - 2) + 2 * (i + 1) := by ring
      calc i * (2 * (m + 1) - i - 1) + 2 * ((m + 1) - i - 2)
        _ = i * (2 * m - i - 1) + 2 * (m - i - 2) + 2 * (i + 1) := f_step
        _ ≤ (m - 2) * (m + 1) + 2 * (i + 1) := by omega
        _ ≤ (m - 2) * (m + 1) + 2 * (m - 1) := by omega
        _ ≤ (m - 1) * (m + 2) := by
            have key : (m - 2) * (m + 1) + 2 = m * (m - 1) := by
              have hsub : m - 2 + 1 = m - 1 := by omega
              calc (m - 2) * (m + 1) + 2
                _ = (m - 2) * m + (m - 2) + 2 := by rw [Nat.mul_add, Nat.mul_one]
                _ = (m - 2) * m + m := by omega
                _ = m * (m - 2) + m * 1 := by rw [Nat.mul_comm (m-2) m, Nat.mul_one]
                _ = m * ((m - 2) + 1) := by rw [← Nat.mul_add]
                _ = m * (m - 1) := by rw [hsub]
            have combine : m * (m - 1) + 2 * (m - 1) = (m + 2) * (m - 1) := by
              rw [← Nat.add_mul]
            have sum_eq : (m - 2) * (m + 1) + 2 * (m - 1) + 2 = (m + 2) * (m - 1) := by
              calc (m - 2) * (m + 1) + 2 * (m - 1) + 2
                _ = (m - 2) * (m + 1) + 2 + 2 * (m - 1) := by ring
                _ = m * (m - 1) + 2 * (m - 1) := by rw [key]
                _ = (m + 2) * (m - 1) := combine
            have comm : (m + 2) * (m - 1) = (m - 1) * (m + 2) := Nat.mul_comm _ _
            omega
    | inr hi_eq =>
      have heq : i = m - 1 := by omega
      subst heq
      have h1 : 2 * (m + 1) - (m - 1) - 1 = m + 2 := by omega
      have h2 : (m + 1) - (m - 1) - 2 = 0 := by omega
      have h3 : m + 1 - 2 = m - 1 := by omega
      have h4 : m + 1 + 1 = m + 2 := by omega
      simp only [h1, h2, h3, h4, Nat.mul_zero, Nat.add_zero, le_refl]

/-- Edge variable indices are in range [0, edgeVarCount n) -/
lemma edgeVarIndex_lt_edgeVarCount (n : Nat) (i j : Fin n) (h : i < j) :
    PropVar.edgeVarIndex n i j h < PropVar.edgeVarCount n := by
  unfold PropVar.edgeVarIndex PropVar.edgeVarCount
  have hi : i.val < n := i.isLt
  have hj : j.val < n := j.isLt
  have hij : i.val < j.val := h
  have hn : n ≥ 2 := by omega
  have hi' : i.val ≤ n - 2 := by omega
  have hkey : i.val * (2 * n - i.val - 1) + 2 * (j.val - i.val - 1) < n * (n - 1) := by
    calc i.val * (2 * n - i.val - 1) + 2 * (j.val - i.val - 1)
      _ ≤ i.val * (2 * n - i.val - 1) + 2 * (n - i.val - 2) := by omega
      _ ≤ (n - 2) * (n + 1) := edgeIndex_sum_bound n i.val hn hi'
      _ < n * (n - 1) := n_sub2_mul_lt n hn
  calc i.val * (2 * n - i.val - 1) / 2 + (j.val - i.val - 1)
    _ ≤ (i.val * (2 * n - i.val - 1) + 2 * (j.val - i.val - 1)) / 2 := by
        have := Nat.add_mul_div_left (i.val * (2 * n - i.val - 1)) (j.val - i.val - 1) (by omega : 0 < 2)
        omega
    _ < n * (n - 1) / 2 := Nat.div_lt_div_of_lt_of_dvd (even_n_mul_pred n) hkey

/-- Every edge (i, j) with i < j appears in allEdgesLex n -/
lemma mem_allEdgesLex (n : Nat) (i j : Fin n) (h : i < j) :
    (i, j) ∈ allEdgesLex n := by
  unfold allEdgesLex
  rw [List.mem_flatten]
  refine ⟨((List.finRange n).filter (i < ·)).map fun j' => (i, j'), ?_, ?_⟩
  · rw [List.mem_map]
    exact ⟨i, List.mem_finRange i, rfl⟩
  · rw [List.mem_map]
    refine ⟨j, ?_, rfl⟩
    rw [List.mem_filter]
    exact ⟨List.mem_finRange j, decide_eq_true h⟩

/-- Translate a `PropVar n` assignment to a `Nat` assignment, inverting `PropVar.toDIMACS`.
    Edge variables are looked up by index; aux variables are offset past the edge range. -/
def mkNatAssignment (n : Nat) (σ : Assignment n) : Nat → Bool := fun k =>
  if h : k < PropVar.edgeVarCount n then
    let edges := allEdgesLex n
    match edges.find? (fun (i, j) =>
      if hij : i < j then PropVar.edgeVarIndex n i j hij == k else false) with
    | some (i, j) =>
      if hij : i < j then σ (.edge i j hij)
      else false
    | none => false
  else
    σ (.aux (k - PropVar.edgeVarCount n))

/-- mkNatAssignment correctly inverts toDIMACS for aux variables -/
lemma mkNatAssignment_aux (n : Nat) (σ : Assignment n) (k : Nat) :
    mkNatAssignment n σ (PropVar.edgeVarCount n + k) = σ (.aux k) := by
  unfold mkNatAssignment
  have h : ¬(PropVar.edgeVarCount n + k < PropVar.edgeVarCount n) := by omega
  simp only [h, ↓reduceDIte, Nat.add_sub_cancel_left]

/-- edgeVarIndex doesn't depend on the proof term -/
lemma edgeVarIndex_proof_irrel (n : Nat) (i j : Fin n) (h1 h2 : i < j) :
    PropVar.edgeVarIndex n i j h1 = PropVar.edgeVarIndex n i j h2 := rfl

/-- Helper: row start function f(i) = i * (2n - i - 1) / 2 -/
private def rowStart (n : Nat) (i : Nat) : Nat := i * (2 * n - i - 1) / 2

/-- Helper: (a + 2 * b) / 2 = a / 2 + b when 2 | a -/
private lemma add_two_mul_div_two (a b : Nat) (h : 2 ∣ a) : (a + 2 * b) / 2 = a / 2 + b := by
  obtain ⟨k, rfl⟩ := h
  simp [Nat.add_mul_div_left]

/-- Algebraic identity: (i+1) * (2n - i - 2) = i * (2n - i - 1) + 2 * (n - i - 1) -/
private lemma rowStart_step_pre (n i : Nat) (hi : i + 1 < n) :
    (i + 1) * (2 * n - i - 2) = i * (2 * n - i - 1) + 2 * (n - i - 1) := by
  have h1 : 2 ≤ 2 * n - i := by omega
  have h2 : 1 ≤ 2 * n - i := by omega
  have h3 : 1 ≤ n - i := by omega
  have c1 : ((2 * n - i - 2 : Nat) : Int) = ((2 * n - i : Nat) : Int) - 2 := by
    rw [Nat.cast_sub h1]; simp
  have c2 : ((2 * n - i - 1 : Nat) : Int) = ((2 * n - i : Nat) : Int) - 1 := by
    rw [Nat.cast_sub h2]; simp
  have c3 : ((n - i - 1 : Nat) : Int) = ((n - i : Nat) : Int) - 1 := by
    rw [Nat.cast_sub h3]; simp
  have c4 : ((2 * n - i : Nat) : Int) = (2 : Int) * n - i := by
    rw [Nat.cast_sub (by omega : i ≤ 2 * n)]; simp
  have c5 : ((n - i : Nat) : Int) = (n : Int) - i := by
    rw [Nat.cast_sub (by omega : i ≤ n)]
  apply Int.ofNat_inj.mp
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  rw [c1, c2, c3, c4, c5]
  ring

/-- i * (2n - i - 1) is always even -/
private lemma even_row_formula (n i : Nat) : 2 ∣ i * (2 * n - i - 1) := by
  by_cases hi : i % 2 = 0
  · have hdiv : 2 ∣ i := Nat.dvd_of_mod_eq_zero hi
    exact hdiv.mul_right _
  · have hodd : i % 2 = 1 := by omega
    by_cases hle : i ≤ 2 * n
    · by_cases hle2 : i + 1 ≤ 2 * n
      · have hmod2 : (2 * n - i - 1) % 2 = 0 := by omega
        have hdiv : 2 ∣ (2 * n - i - 1) := Nat.dvd_of_mod_eq_zero hmod2
        exact hdiv.mul_left _
      · have heq : 2 * n - i - 1 = 0 := by omega
        simp [heq]
    · have heq : 2 * n - i - 1 = 0 := by omega
      simp [heq]

/-- The next row starts after the current row ends -/
private lemma rowStart_step (n : Nat) (i : Nat) (hi : i + 1 < n) :
    rowStart n (i + 1) = rowStart n i + (n - i - 1) := by
  unfold rowStart
  have hsimp : 2 * n - (i + 1) - 1 = 2 * n - i - 2 := by omega
  rw [hsimp]
  have hpre := rowStart_step_pre n i hi
  have heven := even_row_formula n i
  rw [hpre]
  exact add_two_mul_div_two _ _ heven

/-- edgeVarIndex = rowStart + offset -/
private lemma edgeVarIndex_eq_rowStart_plus_offset (n : Nat) (i j : Nat) (hi : i < n) (hj : j < n) (hij : i < j) :
    PropVar.edgeVarIndex n ⟨i, hi⟩ ⟨j, hj⟩ hij = rowStart n i + (j - i - 1) := by
  unfold PropVar.edgeVarIndex rowStart
  rfl

/-- Maximum index in row i is rowStart(i) + (n - i - 2) when i + 1 < n -/
private lemma rowMaxIndex (n : Nat) (i j : Nat) (hi : i < n) (hj : j < n) (hij : i < j) :
    PropVar.edgeVarIndex n ⟨i, hi⟩ ⟨j, hj⟩ hij ≤ rowStart n i + (n - i - 2) := by
  rw [edgeVarIndex_eq_rowStart_plus_offset]
  have hj_bound : j ≤ n - 1 := by omega
  omega

/-- Minimum index in row i is rowStart(i) (when j = i + 1) -/
private lemma rowMinIndex (n : Nat) (i j : Nat) (hi : i < n) (hj : j < n) (hij : i < j) :
    rowStart n i ≤ PropVar.edgeVarIndex n ⟨i, hi⟩ ⟨j, hj⟩ hij := by
  rw [edgeVarIndex_eq_rowStart_plus_offset]
  omega

/-- Rows don't overlap: max of row i < min of row i+1 -/
private lemma row_disjoint (n : Nat) (i : Nat) (hi : i + 1 < n) :
    rowStart n i + (n - i - 2) < rowStart n (i + 1) := by
  rw [rowStart_step n i hi]
  omega

/-- Transitivity: if i₁ < i₂ then max(row i₁) < min(row i₂) -/
private lemma row_disjoint_trans (n : Nat) (i₁ i₂ : Nat) (hi₂ : i₂ < n) (hlt : i₁ < i₂) :
    rowStart n i₁ + (n - i₁ - 2) < rowStart n i₂ := by
  induction i₂ with
  | zero => omega
  | succ i₂' ih =>
    cases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with
    | inl hlt' =>
      have hi₂'_lt : i₂' < n := by omega
      have ih' := ih hi₂'_lt hlt'
      calc rowStart n i₁ + (n - i₁ - 2)
          < rowStart n i₂' := ih'
        _ ≤ rowStart n (i₂' + 1) := by
            rw [rowStart_step n i₂' hi₂]
            omega
    | inr heq =>
      subst heq
      exact row_disjoint n i₁ hi₂

/-- edgeVarIndex is injective: different edges have different indices -/
lemma edgeVarIndex_injective (n : Nat) (i₁ j₁ : Fin n) (h₁ : i₁ < j₁)
    (i₂ j₂ : Fin n) (h₂ : i₂ < j₂)
    (heq : PropVar.edgeVarIndex n i₁ j₁ h₁ = PropVar.edgeVarIndex n i₂ j₂ h₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  by_cases hi : i₁ = i₂
  · constructor
    · exact hi
    · unfold PropVar.edgeVarIndex at heq
      subst hi
      have hj_eq : j₁.val - i₁.val - 1 = j₂.val - i₁.val - 1 := by omega
      have hj₁_pos : i₁.val < j₁.val := h₁
      have hj₂_pos : i₁.val < j₂.val := h₂
      ext
      omega

  · cases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with
    | inl hi_lt =>
      exfalso
      have hmax := rowMaxIndex n i₁.val j₁.val i₁.isLt j₁.isLt h₁
      have hmin := rowMinIndex n i₂.val j₂.val i₂.isLt j₂.isLt h₂
      have hdisj : rowStart n i₁.val + (n - i₁.val - 2) < rowStart n i₂.val :=
        row_disjoint_trans n i₁.val i₂.val i₂.isLt hi_lt
      have h1 : PropVar.edgeVarIndex n i₁ j₁ h₁ ≤ rowStart n i₁.val + (n - i₁.val - 2) := hmax
      have h2 : rowStart n i₂.val ≤ PropVar.edgeVarIndex n i₂ j₂ h₂ := hmin
      omega
    | inr hi_gt =>
      exfalso
      have hmax := rowMaxIndex n i₂.val j₂.val i₂.isLt j₂.isLt h₂
      have hmin := rowMinIndex n i₁.val j₁.val i₁.isLt j₁.isLt h₁
      have hdisj : rowStart n i₂.val + (n - i₂.val - 2) < rowStart n i₁.val :=
        row_disjoint_trans n i₂.val i₁.val i₁.isLt hi_gt
      have h1 : PropVar.edgeVarIndex n i₂ j₂ h₂ ≤ rowStart n i₂.val + (n - i₂.val - 2) := hmax
      have h2 : rowStart n i₁.val ≤ PropVar.edgeVarIndex n i₁ j₁ h₁ := hmin
      omega

/-- Helper: find? returns some when there's a satisfying element in the list -/
lemma List.find?_isSome_of_exists {α : Type*} {p : α → Bool} {l : List α} {x : α}
    (hmem : x ∈ l) (hp : p x = true) : (l.find? p).isSome = true := by
  induction l with
  | nil => simp at hmem
  | cons hd tl ih =>
    simp only [List.find?_cons]
    cases hphd : p hd with
    | true => simp
    | false =>
      cases hmem with
      | head => simp [hphd] at hp
      | tail _ htl => exact ih htl

/-- Helper: if find? returns some x, then p x = true -/
lemma List.find?_some_spec {α : Type*} {p : α → Bool} {l : List α} {x : α}
    (hfind : l.find? p = some x) : p x = true := by
  induction l with
  | nil => simp at hfind
  | cons hd tl ih =>
    simp only [List.find?_cons] at hfind
    cases hphd : p hd with
    | true =>
      simp only [hphd, Option.some.injEq] at hfind
      rw [← hfind, hphd]
    | false =>
      simp only [hphd] at hfind
      exact ih hfind

/-- mkNatAssignment correctly inverts toDIMACS for edge variables -/
lemma mkNatAssignment_edge (n : Nat) (σ : Assignment n) (i j : Fin n) (h : i < j) :
    mkNatAssignment n σ (PropVar.edgeVarIndex n i j h) = σ (.edge i j h) := by
  unfold mkNatAssignment
  have hlt : PropVar.edgeVarIndex n i j h < PropVar.edgeVarCount n := edgeVarIndex_lt_edgeVarCount n i j h
  simp only [hlt, ↓reduceDIte]
  set k := PropVar.edgeVarIndex n i j h
  set edges := allEdgesLex n
  set pred := (fun (p : Fin n × Fin n) =>
    if hp : p.1 < p.2 then PropVar.edgeVarIndex n p.1 p.2 hp == k else false)
  have hmem : (i, j) ∈ edges := mem_allEdgesLex n i j h
  have hpred : pred (i, j) = true := by
    simp only [pred, h, ↓reduceDIte]
    have heq : PropVar.edgeVarIndex n i j h = k := edgeVarIndex_proof_irrel n i j h h
    simp only [heq, beq_self_eq_true]
  have hsome : (edges.find? pred).isSome = true := List.find?_isSome_of_exists hmem hpred
  cases hfind : edges.find? pred with
  | none => simp [hfind] at hsome
  | some result =>
    obtain ⟨i', j'⟩ := result
    have hpred' : pred (i', j') = true := List.find?_some_spec hfind
    simp only [pred] at hpred'
    split_ifs at hpred' with hij'
    simp only [beq_iff_eq] at hpred'
    have ⟨hi_eq, hj_eq⟩ := edgeVarIndex_injective n i' j' hij' i j h hpred'
    subst hi_eq hj_eq
    simp only [h, ↓reduceDIte]


lemma propLitToNatLit_eval (n : Nat) (l : Literal (PropVar n)) (σ : Assignment n) :
    Literal.eval σ l = Literal.eval (mkNatAssignment n σ) (propLitToNatLit n l) := by
  unfold Literal.eval propLitToNatLit PropVar.toDIMACS PropVar.toNat
  cases hv : l.1 with
  | edge i j hij => congr 1; exact (mkNatAssignment_edge n σ i j hij).symm
  | aux k => congr 1; exact (mkNatAssignment_aux n σ k).symm

lemma propClauseToNatClause_sat_of_sat (n : Nat) (c : Clause (PropVar n)) (σ : Assignment n)
    (hsat : Clause.eval σ c = true) :
    Clause.eval (mkNatAssignment n σ) (propClauseToNatClause n c) = true := by
  unfold Clause.eval at hsat ⊢
  unfold propClauseToNatClause
  simp only [List.any_map]
  have heq : (Literal.eval (mkNatAssignment n σ) ∘ propLitToNatLit n) = Literal.eval σ := by
    funext l
    exact (propLitToNatLit_eval n l σ).symm
  rw [heq]
  exact hsat

/-- CNF satisfiability is preserved by the `PropVar → Nat` translation. -/
lemma propCNFToNatCNF_sat_of_sat (n : Nat) (f : CNF (PropVar n)) (σ : Assignment n)
    (hsat : CNF.eval σ f = true) :
    CNF.eval (mkNatAssignment n σ) (propCNFToNatCNF n f) = true := by
  unfold CNF.eval at hsat ⊢
  unfold propCNFToNatCNF
  simp only [List.all_map]
  rw [List.all_eq_true] at hsat ⊢
  intro c hc
  exact propClauseToNatClause_sat_of_sat n c σ (hsat c hc)

theorem edgeLit_eval_agreeOnEdges (i j : Fin n) (hij : i < j) (pol : Bool)
    (σ₁ σ₂ : Assignment n) (h : agreeOnEdges σ₁ σ₂) :
    Literal.eval σ₁ (PropVar.edge i j hij, pol) = Literal.eval σ₂ (PropVar.edge i j hij, pol) := by
  unfold Literal.eval
  rw [h i j hij]

theorem edgeClause_eval_agreeOnEdges (lits : List (SignedEdge n))
    (σ₁ σ₂ : Assignment n) (h : agreeOnEdges σ₁ σ₂) :
    Clause.eval σ₁ (lits.map fun se => (PropVar.edge se.u se.v se.h, se.polarity)) =
    Clause.eval σ₂ (lits.map fun se => (PropVar.edge se.u se.v se.h, se.polarity)) := by
  unfold Clause.eval
  simp only [List.any_map]
  congr 1
  funext se
  exact edgeLit_eval_agreeOnEdges se.u se.v se.h se.polarity σ₁ σ₂ h

theorem SymBreakCertificate.toPropCNF_agreeOnEdges (cert : SymBreakCertificate n)
    (σ₁ σ₂ : Assignment n) (h : agreeOnEdges σ₁ σ₂) :
    CNF.eval σ₁ cert.toPropCNF = CNF.eval σ₂ cert.toPropCNF := by
  unfold toPropCNF CNF.eval
  simp only [List.all_map]
  congr 1
  funext c
  exact edgeClause_eval_agreeOnEdges c.literals σ₁ σ₂ h

def evalCombined (σ : Assignment n) (spec : EncodingSpec n) (cert : SymBreakCertificate n) : Bool :=
  CNF.eval σ spec.encoding && CNF.eval σ (cert.toPropCNF)

/-- Core trust model theorem for `PropGraph`: LRAT unsatisfiability of the combined
    CNF (encoding ++ symbreak) implies no graph has the specified property. -/
theorem trustModel_impossibility_propgraph
    (n : Nat) (spec : EncodingSpec n) (cert : SymBreakCertificate n)
    (combinedCNF : CNF Nat)
    (hcombined : combinedCNF = propCNFToNatCNF n (spec.encoding ++ cert.toPropCNF))
    (lratProof : Array Std.Tactic.BVDecide.LRAT.IntAction)
    (hLRAT : LRAT.checkProof lratProof combinedCNF = true) :
    ∀ G : PropGraph n, ¬spec.property G.toSimpleGraph := by
  intro G hP
  have hUnsat : CNF.Unsat combinedCNF := LRAT.checkProof_sound lratProof combinedCNF hLRAT
  obtain ⟨G', hG'_min, hG'_P⟩ := exists_lexMinimal_with_property n spec.property
    spec.property_iso_invariant G hP
  let σ := G'.toAssignment
  obtain ⟨σ', hagree, henc_sat⟩ := spec.complete σ (by
    rw [PropGraph.fromAssignment_toAssignment]
    exact hG'_P)
  have hsym_sat : ∀ c ∈ cert.clauses, c.eval G' = true := cert.all_satisfied G' hG'_min
  have hcert_sat_σ : CNF.eval σ cert.toPropCNF = true := by
    rw [SymBreakCertificate.toPropCNF_eval]
    exact hsym_sat
  have hcert_sat : CNF.eval σ' cert.toPropCNF = true := by
    rw [SymBreakCertificate.toPropCNF_agreeOnEdges cert σ' σ hagree]
    exact hcert_sat_σ
  have hcombined_prop_sat : CNF.eval σ' (spec.encoding ++ cert.toPropCNF) = true := by
    rw [CNF.eval_append_iff]
    exact ⟨henc_sat, hcert_sat⟩
  have hnat_sat : CNF.eval (mkNatAssignment n σ') (propCNFToNatCNF n (spec.encoding ++ cert.toPropCNF)) = true :=
    propCNFToNatCNF_sat_of_sat n (spec.encoding ++ cert.toPropCNF) σ' hcombined_prop_sat
  rw [hcombined] at hUnsat
  have hfalse := hUnsat (mkNatAssignment n σ')
  rw [hnat_sat] at hfalse
  exact nomatch hfalse

/-- Main trust model theorem: if the combined CNF (encoding ++ symbreak) is UNSAT
    (verified by LRAT), then no `SimpleGraph (Fin n)` satisfies the property. -/
theorem trustModel_impossibility
    (n : Nat) (spec : EncodingSpec n) (cert : SymBreakCertificate n)
    (combinedCNF : CNF Nat)
    (hcombined : combinedCNF = propCNFToNatCNF n (spec.encoding ++ cert.toPropCNF))
    (lratProof : Array Std.Tactic.BVDecide.LRAT.IntAction)
    (hLRAT : LRAT.checkProof lratProof combinedCNF = true) :
    ∀ G : SimpleGraph (Fin n), [DecidableRel G.Adj] → ¬spec.property G := by
  intro G _decG hP
  let pg := PropGraph.fromSimpleGraph G
  have hP' : spec.property pg.toSimpleGraph := by
    rw [PropGraph.fromSimpleGraph_toSimpleGraph]
    exact hP
  exact trustModel_impossibility_propgraph n spec cert combinedCNF hcombined lratProof hLRAT pg hP'

end LeanSMS
