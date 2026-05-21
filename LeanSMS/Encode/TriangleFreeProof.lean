/-
  LeanSMS - Triangle-Free Encoding Correctness Proofs
  Soundness: If CNF is satisfiable, decoded graph is triangle-free
-/

import LeanSMS.Encode.TriangleFree
import Mathlib.Combinatorics.SimpleGraph.Clique

namespace LeanSMS.Encode

open LeanSMS

/-! ## Helper lemmas -/

/-- If a forbidding clause is satisfied, at least one edge of the triangle is absent -/
lemma forbidTriangleClause_sat {n : Nat} {σ : Assignment n}
    {i j k : Fin n} (hij : i < j) (hjk : j < k)
    (hsat : Clause.eval σ (forbidTriangleClause i j k hij hjk) = true) :
    σ (.edge i j hij) = false ∨ σ (.edge j k hjk) = false ∨
    σ (.edge i k (Nat.lt_trans hij hjk)) = false := by
  unfold forbidTriangleClause at hsat
  simp only [Clause.eval, Literal.neg] at hsat
  simp only [List.any_cons, List.any_nil, Bool.or_false] at hsat
  simp only [Literal.eval] at hsat
  cases h1 : σ (.edge i j hij) <;> cases h2 : σ (.edge j k hjk) <;>
    cases h3 : σ (.edge i k (Nat.lt_trans hij hjk)) <;>
    simp_all

/-- The triangles list contains all valid triples -/
lemma mem_triangles {n : Nat} {i j k : Fin n} (hij : i < j) (hjk : j < k) :
    (i, j, k) ∈ triangles n := by
  unfold triangles
  simp only [List.mem_flatten, List.mem_map, List.mem_finRange, true_and]
  refine ⟨_, ⟨i, rfl⟩, ?_⟩
  simp only [List.mem_flatten, List.mem_filterMap, List.mem_finRange, true_and]
  refine ⟨List.filterMap (fun k' => if _h' : j < k' then some (i, j, k') else none)
          (List.finRange n), ⟨j, ?_⟩, ?_⟩
  · simp [hij]
  · simp only [List.mem_filterMap, List.mem_finRange, true_and]
    use k
    simp [hjk]

/-- If encodeTriangleFree is satisfied, every triangle has a missing edge -/
lemma encodeTriangleFree_no_triangle {n : Nat} {σ : Assignment n}
    (hsat : CNF.eval σ (encodeTriangleFree n) = true)
    {i j k : Fin n} (hij : i < j) (hjk : j < k) :
    σ (.edge i j hij) = false ∨ σ (.edge j k hjk) = false ∨
    σ (.edge i k (Nat.lt_trans hij hjk)) = false := by
  have hmem : forbidTriangleClause i j k hij hjk ∈ (encodeTriangleFree n) := by
    unfold encodeTriangleFree
    simp only [List.mem_filterMap]
    use (i, j, k)
    constructor
    · exact mem_triangles hij hjk
    · simp [hij, hjk]
  unfold CNF.eval at hsat
  have hclause := List.all_eq_true.mp hsat (forbidTriangleClause i j k hij hjk) hmem
  exact forbidTriangleClause_sat hij hjk hclause

/-- Adjacency in PropGraph.toSimpleGraph means the edge variable is true -/
lemma PropGraph_adj_iff_edge {n : Nat} (σ : Assignment n) (i j : Fin n) :
    (PropGraph.fromAssignment σ).toSimpleGraph.Adj i j ↔
    (if h : i < j then σ (.edge i j h) = true
     else if h' : j < i then σ (.edge j i h') = true
     else False) := by
  simp only [PropGraph.toSimpleGraph, PropGraph.fromAssignment]
  constructor
  · intro h
    split_ifs at h ⊢ with hij hji <;> exact h
  · intro h
    split_ifs at h ⊢ with hij hji <;> exact h

/-! ## Main soundness theorem -/

/-- Soundness: If the triangle-free CNF is satisfied, the decoded graph is triangle-free -/
theorem encodeTriangleFree_sound {n : Nat} (σ : Assignment n)
    (hsat : CNF.eval σ (encodeTriangleFree n) = true) :
    (PropGraph.fromAssignment σ).toSimpleGraph.CliqueFree 3 := by
  let G := (PropGraph.fromAssignment σ).toSimpleGraph
  rw [SimpleGraph.cliqueFree_iff]
  by_contra h
  rw [not_isEmpty_iff] at h
  obtain ⟨f⟩ := h
  let a := f 0
  let b := f 1
  let c := f 2
  have hab : G.Adj a b := f.map_adj_iff.mpr (by decide : (0 : Fin 3) ≠ 1)
  have hac : G.Adj a c := f.map_adj_iff.mpr (by decide : (0 : Fin 3) ≠ 2)
  have hbc : G.Adj b c := f.map_adj_iff.mpr (by decide : (1 : Fin 3) ≠ 2)
  have hab_ne : a ≠ b := f.injective.ne (by decide)
  have hac_ne : a ≠ c := f.injective.ne (by decide)
  have hbc_ne : b ≠ c := f.injective.ne (by decide)
  rw [PropGraph_adj_iff_edge] at hab hac hbc
  by_cases h1 : a < b
  · by_cases h2 : b < c
    · have h3 : a < c := Nat.lt_trans h1 h2
      simp only [h1, h2, h3, dif_pos] at hab hac hbc
      have := encodeTriangleFree_no_triangle hsat h1 h2
      simp_all
    · by_cases h3 : a < c
      · have hcb : c < b := Nat.lt_of_le_of_ne (Nat.not_lt.mp h2) (hbc_ne ∘ Fin.ext ∘ Eq.symm)
        simp only [h1, h3, hcb, dif_pos] at hab hac hbc
        have := encodeTriangleFree_no_triangle hsat h3 hcb
        simp_all
      · have hca : c < a := Nat.lt_of_le_of_ne (Nat.not_lt.mp h3) (hac_ne ∘ Fin.ext ∘ Eq.symm)
        have hcb : c < b := Nat.lt_trans hca h1
        have hna : ¬(a < c) := Nat.lt_asymm hca
        have hnb : ¬(b < c) := Nat.lt_asymm hcb
        simp only [h1, hna, hnb, dif_pos, dif_neg, not_false_eq_true] at hab hac hbc
        have := encodeTriangleFree_no_triangle hsat hca h1
        simp_all
  · have hba : b < a := Nat.lt_of_le_of_ne (Nat.not_lt.mp h1) (hab_ne ∘ Fin.ext ∘ Eq.symm)
    by_cases h2 : b < c
    · by_cases h3 : a < c
      · simp only [hba, h2, h3, dif_pos] at hab hac hbc
        have := encodeTriangleFree_no_triangle hsat hba h3
        simp_all
      · have hca : c < a := Nat.lt_of_le_of_ne (Nat.not_lt.mp h3) (hac_ne ∘ Fin.ext ∘ Eq.symm)
        have hna : ¬(a < b) := Nat.lt_asymm hba
        have hnc : ¬(a < c) := Nat.lt_asymm hca
        simp only [h2, hna, hnc, dif_pos, dif_neg, not_false_eq_true] at hab hac hbc
        have := encodeTriangleFree_no_triangle hsat h2 hca
        simp_all
    · have hcb : c < b := Nat.lt_of_le_of_ne (Nat.not_lt.mp h2) (hbc_ne ∘ Fin.ext ∘ Eq.symm)
      by_cases h3 : a < c
      · omega
      · have hca : c < a := Nat.lt_trans hcb hba
        have hna : ¬(a < b) := Nat.lt_asymm hba
        have hnb : ¬(b < c) := Nat.lt_asymm hcb
        have hnc : ¬(a < c) := Nat.lt_asymm hca
        simp only [hna, hnb, hnc, dif_neg, not_false_eq_true] at hab hac hbc
        have := encodeTriangleFree_no_triangle hsat hcb hba
        simp_all

/-! ## Completeness theorem -/

/-- Helper: If a triangle-free graph has no edge for some pair, the forbidding clause is satisfied -/
lemma forbidTriangleClause_complete {n : Nat} {σ : Assignment n}
    {i j k : Fin n} (hij : i < j) (hjk : j < k)
    (hnot : σ (.edge i j hij) = false ∨ σ (.edge j k hjk) = false ∨
            σ (.edge i k (Nat.lt_trans hij hjk)) = false) :
    Clause.eval σ (forbidTriangleClause i j k hij hjk) = true := by
  unfold forbidTriangleClause
  simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false]
  simp only [Literal.eval, Literal.neg]
  rcases hnot with h | h | h
  · simp [h]
  · simp [h]
  · simp [h]

/-- Triangle-free graphs have no 3-clique embedding -/
lemma cliqueFree_no_triangle {n : Nat} {G : SimpleGraph (Fin n)}
    (hfree : G.CliqueFree 3) {a b c : Fin n} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) :
    False := by
  rw [SimpleGraph.cliqueFree_iff] at hfree
  rw [isEmpty_iff] at hfree
  apply hfree
  let f : Fin 3 → Fin n := fun i => match i with | 0 => a | 1 => b | 2 => c
  have hinj : Function.Injective f := by
    intro x y hxy
    match x, y with
    | 0, 0 => rfl
    | 1, 1 => rfl
    | 2, 2 => rfl
    | 0, 1 => exact (G.ne_of_adj hab hxy).elim
    | 0, 2 => exact (G.ne_of_adj hac hxy).elim
    | 1, 0 => exact (G.ne_of_adj hab.symm hxy).elim
    | 1, 2 => exact (G.ne_of_adj hbc hxy).elim
    | 2, 0 => exact (G.ne_of_adj hac.symm hxy).elim
    | 2, 1 => exact (G.ne_of_adj hbc.symm hxy).elim
  have hadj : ∀ x y, G.Adj (f x) (f y) ↔ (SimpleGraph.completeGraph (Fin 3)).Adj x y := by
    intro x y
    simp only [SimpleGraph.completeGraph_eq_top, SimpleGraph.top_adj]
    match x, y with
    | 0, 0 => simp [SimpleGraph.irrefl, f]
    | 1, 1 => simp [SimpleGraph.irrefl, f]
    | 2, 2 => simp [SimpleGraph.irrefl, f]
    | 0, 1 => simp only [f]; exact ⟨fun _ => by decide, fun _ => hab⟩
    | 0, 2 => simp only [f]; exact ⟨fun _ => by decide, fun _ => hac⟩
    | 1, 0 => simp only [f]; exact ⟨fun _ => by decide, fun _ => hab.symm⟩
    | 1, 2 => simp only [f]; exact ⟨fun _ => by decide, fun _ => hbc⟩
    | 2, 0 => simp only [f]; exact ⟨fun _ => by decide, fun _ => hac.symm⟩
    | 2, 1 => simp only [f]; exact ⟨fun _ => by decide, fun _ => hbc.symm⟩
  exact ⟨⟨f, hinj⟩, @hadj⟩

/-- Completeness: If the graph is triangle-free, the CNF is satisfied -/
theorem encodeTriangleFree_complete {n : Nat} (σ : Assignment n)
    (hfree : (PropGraph.fromAssignment σ).toSimpleGraph.CliqueFree 3) :
    CNF.eval σ (encodeTriangleFree n) = true := by
  unfold CNF.eval encodeTriangleFree
  rw [List.all_eq_true]
  intro clause hmem
  simp only [List.mem_filterMap] at hmem
  obtain ⟨⟨i, j, k⟩, _, hclause⟩ := hmem
  split_ifs at hclause with hij hjk
  · simp only [Option.some.injEq] at hclause
    rw [← hclause]
    apply forbidTriangleClause_complete
    by_contra hall
    push_neg at hall
    obtain ⟨hij_edge, hjk_edge, hik_edge⟩ := hall
    have hij_true : σ (.edge i j hij) = true := by
      cases h : σ (.edge i j hij) <;> simp_all
    have hjk_true : σ (.edge j k hjk) = true := by
      cases h : σ (.edge j k hjk) <;> simp_all
    have hik : i < k := Nat.lt_trans hij hjk
    have hik_true : σ (.edge i k hik) = true := by
      cases h : σ (.edge i k hik) <;> simp_all
    let G := (PropGraph.fromAssignment σ).toSimpleGraph
    have hadj_ij : G.Adj i j := by
      show (PropGraph.fromAssignment σ).edge i j = true
      simp only [PropGraph.fromAssignment, hij, dif_pos]
      exact hij_true
    have hadj_jk : G.Adj j k := by
      show (PropGraph.fromAssignment σ).edge j k = true
      simp only [PropGraph.fromAssignment, hjk, dif_pos]
      exact hjk_true
    have hadj_ik : G.Adj i k := by
      show (PropGraph.fromAssignment σ).edge i k = true
      simp only [PropGraph.fromAssignment, hik, dif_pos]
      exact hik_true
    exact cliqueFree_no_triangle hfree hadj_ij hadj_ik hadj_jk

end LeanSMS.Encode
