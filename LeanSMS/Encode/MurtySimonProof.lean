/-
  LeanSMS - Murty-Simon Encoding Completeness Proof

  This file proves that the Murty-Simon CNF encoding is complete:
  if a graph is diameter-2-critical, non-bipartite (with a witness at vertex 0),
  and has at least ⌊n²/4⌋ edges, then there exists an assignment satisfying the encoding.

  Reference: MurtySimon.lean for the encoding implementation.
-/

import LeanSMS.Encode.MurtySimon
import LeanSMS.Encode.SequentialCounterProof
import LeanSMS.Encode.DegreeConstraintsProof
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace LeanSMS.Encode

open LeanSMS

/-! ## Semantic Definitions

The semantic definitions `IsDiameter2`, `IsCriticalEdge`, `IsDiameter2Critical`,
`HasNonBipartiteWitness`, and `EdgeCount` are imported from `MurtySimon.lean`,
which re-exports them from `LeanSMS.Core.Constraint`. -/

/-- Local alias to EdgeCount for backward compatibility with existing proofs. -/
abbrev edgeCount := @EdgeCount

/-! ## Helper Lemmas -/

/-- Literal.neg evaluates to true iff the variable is false -/
lemma Literal_eval_neg' {n : Nat} (σ : Assignment n) (v : PropVar n) :
    Literal.eval σ (Literal.neg v) = true ↔ σ v = false := by
  simp only [Literal.eval, Literal.neg]
  cases σ v <;> decide

/-- Literal.pos evaluates to true iff the variable is true -/
lemma Literal_eval_pos' {n : Nat} (σ : Assignment n) (v : PropVar n) :
    Literal.eval σ (Literal.pos v) = true ↔ σ v = true := by
  simp only [Literal.eval, Literal.pos]
  cases σ v <;> decide

/-- CNF.eval of append -/
lemma CNF_eval_append' (σ : α → Bool) (cs1 cs2 : CNF α) :
    CNF.eval σ (cs1 ++ cs2) = (CNF.eval σ cs1 && CNF.eval σ cs2) := by
  simp [CNF.eval, List.all_append]

/-- CNF.eval of empty list -/
lemma CNF_eval_nil' (σ : α → Bool) : CNF.eval σ ([] : CNF α) = true := by
  simp [CNF.eval]

/-- CNF.eval as forall over clauses -/
lemma CNF_eval_all' {α : Type*} (σ : α → Bool) (cs : CNF α) :
    CNF.eval σ cs = true ↔ ∀ c ∈ cs, Clause.eval σ c = true := by
  simp only [CNF.eval, List.all_eq_true]

/-- Clause.eval as exists over literals -/
lemma Clause_eval_any' {α : Type*} (σ : α → Bool) (c : Clause α) :
    Clause.eval σ c = true ↔ ∃ l ∈ c, Literal.eval σ l = true := by
  simp only [Clause.eval, List.any_eq_true]

/-- PropGraph edge lookup matches assignment for i < j -/
lemma PropGraph_edge_eq' (σ : Assignment n) (i j : Fin n) (h : i < j) :
    (PropGraph.fromAssignment σ).edge i j = σ (.edge i j h) := by
  simp only [PropGraph.fromAssignment, h, ↓reduceDIte]

/-- Adjacency iff edge variable is true -/
lemma PropGraph_adj_iff_edge' (σ : Assignment n) (i j : Fin n) (h : i < j) :
    (PropGraph.fromAssignment σ).toSimpleGraph.Adj i j ↔ σ (.edge i j h) = true := by
  simp only [PropGraph.toSimpleGraph, PropGraph.fromAssignment, h, ↓reduceDIte]

/-- Adjacency is symmetric in PropGraph -/
lemma PropGraph_adj_symm (σ : Assignment n) (i j : Fin n) :
    (PropGraph.fromAssignment σ).toSimpleGraph.Adj i j ↔
    (PropGraph.fromAssignment σ).toSimpleGraph.Adj j i := by
  constructor <;> exact fun h => (PropGraph.fromAssignment σ).toSimpleGraph.symm h

/-! ## Witness Assignment Construction -/

/-- Semantic value for commonNeighbor[(i,j,k)]: true iff k is a common neighbor of i and j -/
def commonNeighborSem (σ : Assignment n) (i j k : Fin n) : Bool :=
  let G := (PropGraph.fromAssignment σ).toSimpleGraph
  G.Adj i k && G.Adj j k

/-- Semantic value for noCommonNeighbor[(i,j)]: true iff i and j have no common neighbor -/
def noCommonNeighborSem (σ : Assignment n) (i j : Fin n) : Bool :=
  (List.finRange n).all fun k => !(commonNeighborSem σ i j k)

/-- Semantic value for diameterIncreasing[(i,j,k,v1,v2)]:
    true iff edge(v1,k) ∧ ¬edge(v2,k) ∧ v2,k have no common neighbor except possibly in {i,j} -/
def diameterIncreasingSem (σ : Assignment n) (i j k : Fin n) (isFirstDir : Bool) : Bool :=
  let (v1, v2) := if isFirstDir then (i, j) else (j, i)
  let G := (PropGraph.fromAssignment σ).toSimpleGraph
  G.Adj v1 k &&
  !G.Adj v2 k &&
  (List.finRange n).all fun l =>
    l = i || l = j || l = k || !(G.Adj v2 l && G.Adj k l)

/-- Semantic value for nonBipartiteWitness[(u,v)]:
    true iff edge(u,v) ∧ ¬edge(0,u) ∧ ¬edge(0,v) -/
def nonBipartiteWitnessSem (σ : Assignment n) (u v : Fin n) (hv0 : 0 < u.val) : Bool :=
  let G := (PropGraph.fromAssignment σ).toSimpleGraph
  let v0 : Fin n := ⟨0, Nat.lt_of_lt_of_le hv0 (Nat.le_of_lt u.isLt)⟩
  G.Adj u v && !G.Adj v0 u && !G.Adj v0 v

/-- Semantic value for firstNeighborhoodWitness[(x,y)]:
    true iff edge(0,x) ∧ edge(0,y) ∧ edge(x,y) (triangle through 0) -/
def firstNeighborhoodWitnessSem (σ : Assignment n) (x y : Fin n) (hx0 : 0 < x.val) : Bool :=
  let G := (PropGraph.fromAssignment σ).toSimpleGraph
  let v0 : Fin n := ⟨0, Nat.lt_of_lt_of_le hx0 (Nat.le_of_lt x.isLt)⟩
  G.Adj v0 x && G.Adj v0 y && G.Adj x y

/-- Witness assignment for Murty-Simon encoding: agrees with σ on edge variables
    and sets auxiliary variables according to their semantic meaning -/
def murtySimonWitness (n : Nat) (σ : Assignment n) (auxOffset : Nat) : Assignment n := fun v =>
  match v with
  | .edge i j h => σ (.edge i j h)
  | .aux idx =>
    let cnEnd := tripleCount n
    let ncnEnd := cnEnd + pairCount n
    let diEnd := ncnEnd + pairCount n * (2 * (n - 2))
    let nbwEnd := diEnd + (n - 1) * (n - 2) / 2

    if idx < auxOffset then
      false  -- Not a Murty-Simon aux var
    else
      let localIdx := idx - auxOffset
      if localIdx < cnEnd then
        false
      else if localIdx < ncnEnd then
        false
      else if localIdx < diEnd then
        false
      else if localIdx < nbwEnd then
        false
      else
        false

/-- Witness agrees on edge variables -/
lemma murtySimonWitness_Assignment.agreeOnEdges (n : Nat) (σ : Assignment n) (auxOffset : Nat) :
    Assignment.agreeOnEdges (murtySimonWitness n σ auxOffset) σ := by
  intro i j h
  simp only [murtySimonWitness]

/-- Witness evaluates edge variables correctly -/
lemma murtySimonWitness_edge (n : Nat) (σ : Assignment n) (auxOffset : Nat)
    (i j : Fin n) (h : i < j) :
    murtySimonWitness n σ auxOffset (.edge i j h) = σ (.edge i j h) := by
  simp only [murtySimonWitness]

/-! ## CNF Evaluation Helper Lemmas -/

/-- CNF.eval over flatMap is conjunction over all components -/
lemma CNF_eval_flatMap (σ : α → Bool) (l : List β) (f : β → CNF α) :
    CNF.eval σ (l.flatMap f) = l.all fun x => CNF.eval σ (f x) := by
  induction l with
  | nil => simp [CNF.eval]
  | cons x xs ih =>
    simp only [List.flatMap_cons, CNF_eval_append', List.all_cons]
    rw [ih]

/-! ## Component Completeness Lemmas -/

/-- Helper: edgeVar evaluates to the adjacency relation -/
lemma edgeVar_eval_eq_adj {n : Nat} (σ σ' : Assignment n) (a b : Fin n) (hab : a ≠ b)
    (hedge : ∀ x y (h : x < y), σ' (.edge x y h) = σ (.edge x y h)) :
    σ' (edgeVar a b) = (PropGraph.fromAssignment σ).toSimpleGraph.Adj a b := by
  unfold edgeVar
  by_cases h1 : a < b
  · simp only [h1, ↓reduceDIte]
    rw [hedge]
    simp only [PropGraph.toSimpleGraph, PropGraph.fromAssignment, h1, ↓reduceDIte]
  · have h2 : b < a := by
      rcases Nat.lt_trichotomy a.val b.val with h | h | h
      · exact absurd h h1
      · exact absurd (Fin.ext h) hab
      · exact h
    simp only [h1, ↓reduceDIte, h2, ↓reduceDIte]
    rw [hedge]
    simp only [PropGraph.toSimpleGraph, PropGraph.fromAssignment]
    simp only [h1, ↓reduceDIte, h2, ↓reduceDIte]

/-! ### Common Neighbor Encoding -/

/-- A single commonNeighbor variable encoding is satisfied by any witness that
    correctly sets the variable according to whether k is a common neighbor of i,j -/
lemma encodeCommonNeighborVar_complete {n : Nat} (σ : Assignment n)
    (i j k : Fin n) (hij : i < j) (hk_ne : k ≠ i ∧ k ≠ j) (auxOffset : Nat)
    (σ' : Assignment n)
    (hedge : ∀ a b (h : a < b), σ' (.edge a b h) = σ (.edge a b h))
    (hcn : σ' (.aux (auxOffset + commonNeighborIndex n i j k hij)) =
           commonNeighborSem σ i j k) :
    CNF.eval σ' (encodeCommonNeighborVar n i j k hij auxOffset) = true := by
  unfold encodeCommonNeighborVar
  have hcond : (k = i || k = j) = false := by
    simp only [Bool.or_eq_false_iff]
    exact ⟨decide_eq_false hk_ne.1, decide_eq_false hk_ne.2⟩
  rw [hcond]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [CNF.eval, List.all_cons, List.all_cons, List.all_cons, List.all_nil]
  simp only [Bool.and_true]
  rw [Bool.and_eq_true, Bool.and_eq_true]
  have hik_eval := edgeVar_eval_eq_adj σ σ' i k hk_ne.1.symm hedge
  have hjk_eval := edgeVar_eval_eq_adj σ σ' j k hk_ne.2.symm hedge
  simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
             Literal.eval, Literal.neg, Literal.pos, hcn]
  simp only [commonNeighborSem]
  have hik' : σ' (edgeVar i k) = decide ((PropGraph.fromAssignment σ).toSimpleGraph.Adj i k) := by
    cases hb : σ' (edgeVar i k)
    · -- edge var is false => ¬Adj
      symm
      rw [decide_eq_false_iff_not]
      intro hadj
      rw [hb] at hik_eval
      exact Bool.false_ne_true (hik_eval.symm ▸ hadj)
    · -- edge var is true => Adj
      symm
      rw [decide_eq_true_eq]
      rw [hb] at hik_eval
      exact hik_eval ▸ rfl
  have hjk' : σ' (edgeVar j k) = decide ((PropGraph.fromAssignment σ).toSimpleGraph.Adj j k) := by
    cases hb : σ' (edgeVar j k)
    · symm
      rw [decide_eq_false_iff_not]
      intro hadj
      rw [hb] at hjk_eval
      exact Bool.false_ne_true (hjk_eval.symm ▸ hadj)
    · symm
      rw [decide_eq_true_eq]
      rw [hb] at hjk_eval
      exact hjk_eval ▸ rfl
  rw [hik', hjk']
  by_cases hAik : (PropGraph.fromAssignment σ).toSimpleGraph.Adj i k <;>
  by_cases hAjk : (PropGraph.fromAssignment σ).toSimpleGraph.Adj j k <;>
  simp [hAik, hAjk]

/-- All commonNeighbor variable encodings are satisfied -/
lemma encodeAllCommonNeighbors_complete {n : Nat} (σ : Assignment n) (auxOffset : Nat)
    (σ' : Assignment n)
    (hedge : ∀ a b (h : a < b), σ' (.edge a b h) = σ (.edge a b h))
    (hcn : ∀ i j k (hij : i < j), k ≠ i → k ≠ j →
           σ' (.aux (auxOffset + commonNeighborIndex n i j k hij)) =
           commonNeighborSem σ i j k) :
    CNF.eval σ' (encodeAllCommonNeighbors n auxOffset) = true := by
  unfold encodeAllCommonNeighbors
  rw [CNF_eval_flatMap]
  simp only [List.all_eq_true]
  intro ⟨i, j⟩ _hij_mem
  by_cases hij : i < j
  · simp only [hij, ↓reduceDIte]
    rw [CNF_eval_flatMap]
    simp only [List.all_eq_true]
    intro k hk_mem
    simp only [otherVertices, List.mem_filter, List.mem_finRange, true_and,
               Bool.and_eq_true, decide_eq_true_eq, ne_eq] at hk_mem
    exact encodeCommonNeighborVar_complete σ i j k hij ⟨hk_mem.1, hk_mem.2⟩ auxOffset σ'
      hedge (hcn i j k hij hk_mem.1 hk_mem.2)
  · simp only [hij, ↓reduceDIte, CNF.eval, List.all_nil]

/-! ### No Common Neighbor Encoding -/

/-- A single noCommonNeighbor variable encoding is satisfied -/
lemma encodeNoCommonNeighborVar_complete {n : Nat} (σ : Assignment n)
    (i j : Fin n) (hij : i < j) (auxOffset : Nat)
    (σ' : Assignment n)
    (hcn : ∀ k, k ≠ i → k ≠ j →
           σ' (.aux (auxOffset + commonNeighborIndex n i j k hij)) =
           commonNeighborSem σ i j k)
    (hncn : σ' (.aux (auxOffset + noCommonNeighborIndex n i j hij)) =
            noCommonNeighborSem σ i j) :
    CNF.eval σ' (encodeNoCommonNeighborVar n i j hij auxOffset) = true := by
  unfold encodeNoCommonNeighborVar
  simp only [CNF.eval, List.all_map]
  simp only [List.all_eq_true, Function.comp_apply]
  intro k hk_mem
  simp only [otherVertices, List.mem_filter, List.mem_finRange, true_and,
             Bool.and_eq_true, decide_eq_true_eq] at hk_mem
  simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
             Literal.eval, Literal.neg]
  rw [hcn k hk_mem.1 hk_mem.2, hncn]
  cases hcnk : commonNeighborSem σ i j k
  · -- Case: commonNeighborSem = false, so (false == false) = true, first disjunct is true
    rfl
  · -- Case: commonNeighborSem = true, so (true == false) = false, need second disjunct true
    have hncn_false : noCommonNeighborSem σ i j = false := by
      unfold noCommonNeighborSem
      rw [List.all_eq_false]
      refine ⟨k, List.mem_finRange k, ?_⟩
      simp only [hcnk, Bool.not_true]
      exact fun h => Bool.noConfusion h
    rw [hncn_false]
    rfl

/-- All noCommonNeighbor variable encodings are satisfied -/
lemma encodeAllNoCommonNeighbors_complete {n : Nat} (σ : Assignment n) (auxOffset : Nat)
    (σ' : Assignment n)
    (hcn : ∀ i j k (hij : i < j), k ≠ i → k ≠ j →
           σ' (.aux (auxOffset + commonNeighborIndex n i j k hij)) =
           commonNeighborSem σ i j k)
    (hncn : ∀ i j (hij : i < j),
            σ' (.aux (auxOffset + noCommonNeighborIndex n i j hij)) =
            noCommonNeighborSem σ i j) :
    CNF.eval σ' (encodeAllNoCommonNeighbors n auxOffset) = true := by
  unfold encodeAllNoCommonNeighbors
  rw [CNF_eval_flatMap]
  simp only [List.all_eq_true]
  intro ⟨i, j⟩ _hij_mem
  by_cases hij : i < j
  · simp only [hij, ↓reduceDIte]
    exact encodeNoCommonNeighborVar_complete σ i j hij auxOffset σ'
      (fun k hki hkj => hcn i j k hij hki hkj) (hncn i j hij)
  · simp only [hij, ↓reduceDIte, CNF.eval, List.all_nil]

/-! ### Diameter 2 Encoding -/

/-- A single diameter 2 clause for pair (i,j) is satisfied if the graph has diameter ≤ 2 -/
lemma encodeDiameter2Pair_complete {n : Nat} (σ : Assignment n)
    (i j : Fin n) (hij : i < j) (auxOffset : Nat)
    (hD2 : IsDiameter2 (PropGraph.fromAssignment σ).toSimpleGraph)
    (σ' : Assignment n)
    (hedge : ∀ a b (h : a < b), σ' (.edge a b h) = σ (.edge a b h))
    (hcn : ∀ k, k ≠ i → k ≠ j →
           σ' (.aux (auxOffset + commonNeighborIndex n i j k hij)) =
           commonNeighborSem σ i j k) :
    Clause.eval σ' (encodeDiameter2Pair n i j hij auxOffset) = true := by
  unfold encodeDiameter2Pair
  simp only [Clause.eval, List.any_cons, Literal.eval, Literal.pos]
  have hij_ne : i ≠ j := Fin.ne_of_lt hij
  have hD2_ij := hD2 i j hij_ne
  rcases hD2_ij with hAdj | ⟨k, hik, hkj⟩
  · -- Case 1: edge(i,j) exists - first literal is true
    rw [Bool.or_eq_true]
    left
    simp only [beq_true, hedge i j hij]
    simp only [PropGraph.toSimpleGraph] at hAdj
    simp only [PropGraph.fromAssignment, hij, ↓reduceDIte] at hAdj
    exact hAdj
  · -- Case 2: common neighbor k exists
    rw [Bool.or_eq_true]
    right
    simp only [List.any_map, List.any_eq_true]
    have hki : k ≠ i := fun h => by
      rw [h] at hik
      exact (PropGraph.fromAssignment σ).toSimpleGraph.loopless i hik
    have hkj_ne : k ≠ j := fun h => by
      rw [h] at hkj
      exact (PropGraph.fromAssignment σ).toSimpleGraph.loopless j hkj
    refine ⟨k, ?_, ?_⟩
    · -- k ∈ otherVertices n i j
      simp only [otherVertices, List.mem_filter, List.mem_finRange, true_and,
                 Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hki, hkj_ne⟩
    · -- commonNeighbor variable is true
      unfold Literal.eval
      simp only [Function.comp_apply, beq_true]
      rw [hcn k hki hkj_ne]
      simp only [commonNeighborSem]
      simp only [decide_eq_true_eq, Bool.and_eq_true]
      exact ⟨hik, (PropGraph.fromAssignment σ).toSimpleGraph.symm hkj⟩

/-- All diameter 2 clauses are satisfied -/
lemma encodeDiameter2_complete {n : Nat} (σ : Assignment n) (auxOffset : Nat)
    (hD2 : IsDiameter2 (PropGraph.fromAssignment σ).toSimpleGraph)
    (σ' : Assignment n)
    (hedge : ∀ a b (h : a < b), σ' (.edge a b h) = σ (.edge a b h))
    (hcn : ∀ i j k (hij : i < j), k ≠ i → k ≠ j →
           σ' (.aux (auxOffset + commonNeighborIndex n i j k hij)) =
           commonNeighborSem σ i j k) :
    CNF.eval σ' (encodeDiameter2 n auxOffset) = true := by
  unfold encodeDiameter2
  simp only [CNF.eval]
  rw [List.all_eq_true]
  intro p hp
  simp only [List.mem_filterMap] at hp
  obtain ⟨⟨i, j⟩, _, hp_eq⟩ := hp
  split at hp_eq
  case isTrue hij =>
    simp only [Option.some.injEq] at hp_eq
    rw [← hp_eq]
    exact encodeDiameter2Pair_complete σ i j hij auxOffset hD2 σ' hedge
      (fun k hki hkj => hcn i j k hij hki hkj)
  case isFalse _ =>
    exact Option.noConfusion hp_eq

/-! ### Diameter Increasing Encoding -/

/-- A single diameterIncreasing variable encoding is satisfied.
    This lemma shows that the clauses defining the diameterIncreasing variable
    are satisfied when the variable is set according to its semantic definition. -/
lemma encodeDiameterIncreasingVar_complete {n : Nat} (σ : Assignment n)
    (i j k : Fin n) (hij : i < j) (hk_ne : k ≠ i ∧ k ≠ j)
    (isFirstDir : Bool) (auxOffset : Nat)
    (σ' : Assignment n)
    (hedge : ∀ a b (h : a < b), σ' (.edge a b h) = σ (.edge a b h))
    (hcn : ∀ a b c (hab : a < b), c ≠ a → c ≠ b →
           σ' (.aux (auxOffset + commonNeighborIndex n a b c hab)) =
           commonNeighborSem σ a b c)
    (hdi : σ' (.aux (auxOffset + diameterIncreasingIndex n i j k hij isFirstDir)) =
           diameterIncreasingSem σ i j k isFirstDir) :
    CNF.eval σ' (encodeDiameterIncreasingVar n i j k hij isFirstDir auxOffset) = true := by
  unfold encodeDiameterIncreasingVar
  have hguard : (k = i || k = j) = false := by
    simp only [Bool.or_eq_false_iff]
    exact ⟨decide_eq_false hk_ne.1, decide_eq_false hk_ne.2⟩
  rw [hguard]
  simp only [Bool.false_eq_true, ↓reduceIte]

  rw [CNF_eval_append', Bool.and_eq_true]

  set diVar := PropVar.aux (auxOffset + diameterIncreasingIndex n i j k hij isFirstDir) with hdiVar
  set v1 := if isFirstDir then i else j with hv1
  set v2 := if isFirstDir then j else i with hv2

  cases hDiVal : σ' diVar

  case false =>
    constructor
    · -- [c1, c2]
      simp only [CNF.eval, List.all_cons, List.all_nil, Bool.and_true]
      rw [Bool.and_eq_true]
      constructor
      · simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Literal.eval, Literal.neg, Literal.pos]
        rw [Bool.or_eq_true]; right; simp only [hDiVal]
        exact rfl
      · simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Literal.eval, Literal.neg]
        rw [Bool.or_eq_true]; right; exact beq_iff_eq.mpr hDiVal

    · -- c3s: each clause has the form [Literal.neg cnVar, Literal.neg diVar]
      simp only [CNF.eval, List.all_filterMap, List.all_eq_true]
      intro l _hl
      split
      case h_1 x b hl_ne =>
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hl_ne
        split_ifs at hl_ne with h1 h2 h3
        all_goals (
          simp only [Option.some.injEq] at hl_ne
          simp only [← hl_ne, Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
                     Literal.eval, Literal.neg, Bool.or_eq_true]
          right
          exact beq_iff_eq.mpr hDiVal
        )
      case h_2 => rfl

  case true =>
    rw [hdi] at hDiVal
    unfold diameterIncreasingSem at hDiVal
    simp only at hDiVal

    simp only [Bool.and_eq_true] at hDiVal
    obtain ⟨⟨hAdj_v1k, hNotAdj_v2k⟩, hNoCommon⟩ := hDiVal

    constructor
    · -- [c1, c2]
      simp only [CNF.eval, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
      constructor
      · -- c1: edgeV1K ∨ ¬diVar
        simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
                   Literal.eval, Literal.pos]
        rw [Bool.or_eq_true]; left
        simp only [beq_true]
        have hv1k_ne : v1 ≠ k := by
          simp only [hv1]
          cases isFirstDir <;> have hik := hk_ne.1; have hjk := hk_ne.2
          · exact id (Ne.symm hjk)
          · exact id (Ne.symm hik)
        rw [edgeVar_eval_eq_adj σ]
        · simp_all
        · have heq : (if isFirstDir = true then (i, j) else (j, i)).1 = v1 := by
            simp only [hv1]
            exact apply_ite Prod.fst (isFirstDir = true) (i, j) (j, i)
          exact ne_of_eq_of_ne heq hv1k_ne
        · exact fun x y h => hedge x y h

      · -- c2: ¬edgeV2K ∨ ¬diVar
        simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
                   Literal.eval, Literal.neg]
        rw [Bool.or_eq_true]; left
        have hv2k_ne : v2 ≠ k := by
          simp only [hv2]
          cases isFirstDir <;> have hik := hk_ne.1
          · exact id (Ne.symm hik)
          · exact id (Ne.symm hk_ne.2)
        simp_all
        apply eq_false_of_ne_true
        rw [edgeVar_eval_eq_adj σ]
        · exact hNotAdj_v2k
        · have heq : (if isFirstDir = true then (i,j) else (j,i)).2 = v2 := by
            simp only [hv2]
            exact apply_ite Prod.snd (isFirstDir = true) (i, j) (j, i)
          exact ne_of_eq_of_ne heq hv2k_ne
        · exact fun x y h => hedge x y h

    · -- c3s
      simp only [CNF.eval, List.all_filterMap, List.all_eq_true]
      intro l _hl
      split
      case h_2 => simp
      case h_1 x b hl_ne =>
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hl_ne
        split_ifs at hl_ne with h1 h2 h3
        · -- Case 1: isFirstDir = true, j < k, so cnVar uses (j, k, l)
          simp only [Option.some.injEq] at hl_ne
          simp only [← hl_ne, Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
                     Literal.eval, Literal.neg, Bool.or_eq_true]
          left
          rw [beq_iff_eq]
          have hl_ne_j : l ≠ j := fun h => h1 (Or.inl (Or.inr h))
          have hl_ne_k : l ≠ k := fun h => h1 (Or.inr h)
          rw [hcn j k l h3 hl_ne_j hl_ne_k]
          simp only [commonNeighborSem]
          simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
                     decide_eq_true_eq, Bool.not_eq_true'] at hNoCommon
          have hspec := hNoCommon l
          simp only [h1, false_or, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hspec
          simp only [h2, ↓reduceIte] at hspec
          cases hspec with
          | inl h => simp [decide_eq_false h]
          | inr h => simp [decide_eq_false h]
        · -- Case 2: isFirstDir = true, ¬(j < k), so k < j and cnVar uses (k, j, l)
          rename_i h_kj  -- h_kj : k < j (from the inner if)
          simp only [Option.some.injEq] at hl_ne
          simp only [← hl_ne, Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
                     Literal.eval, Literal.neg, Bool.or_eq_true]
          left
          rw [beq_iff_eq]
          have hl_ne_j : l ≠ j := fun h => h1 (Or.inl (Or.inr h))
          have hl_ne_k : l ≠ k := fun h => h1 (Or.inr h)
          rw [hcn k j l h_kj hl_ne_k hl_ne_j]
          simp only [commonNeighborSem]
          simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
                     decide_eq_true_eq, Bool.not_eq_true'] at hNoCommon
          have hspec := hNoCommon l
          simp only [h1, false_or, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hspec
          simp only [h2, ↓reduceIte] at hspec
          rw [Bool.and_comm]
          cases hspec with
          | inl h => simp [decide_eq_false h]
          | inr h => simp [decide_eq_false h]
        · -- Case 3: isFirstDir = false (so v2 = i), i < k, cnVar uses (i, k, l)
          rename_i h_ik  -- h_ik : i < k
          simp only [Option.some.injEq] at hl_ne
          simp only [← hl_ne, Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
                     Literal.eval, Literal.neg, Bool.or_eq_true]
          left
          rw [beq_iff_eq]
          have hl_ne_i : l ≠ i := fun h => h1 (Or.inl (Or.inl h))
          have hl_ne_k : l ≠ k := fun h => h1 (Or.inr h)
          rw [hcn i k l h_ik hl_ne_i hl_ne_k]
          simp only [commonNeighborSem]
          simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
                     decide_eq_true_eq, Bool.not_eq_true'] at hNoCommon
          have hspec := hNoCommon l
          simp only [h1, false_or, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hspec
          simp only [Bool.not_eq_true] at h2
          simp only [h2, Bool.false_eq_true, ↓reduceIte] at hspec
          cases hspec with
          | inl h => simp only [decide_eq_false h, Bool.false_and]
          | inr h => simp only [decide_eq_false h, Bool.and_false]
        · -- Case 4: isFirstDir = false (so v2 = i), ¬(i < k), so k < i, cnVar uses (k, i, l)
          rename_i h_ki  -- h_ki : k < i
          simp only [Option.some.injEq] at hl_ne
          simp only [← hl_ne, Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
                     Literal.eval, Literal.neg, Bool.or_eq_true]
          left
          rw [beq_iff_eq]
          have hl_ne_i : l ≠ i := fun h => h1 (Or.inl (Or.inl h))
          have hl_ne_k : l ≠ k := fun h => h1 (Or.inr h)
          rw [hcn k i l h_ki hl_ne_k hl_ne_i]
          simp only [commonNeighborSem]
          simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
                     decide_eq_true_eq, Bool.not_eq_true'] at hNoCommon
          have hspec := hNoCommon l
          simp only [h1, false_or, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hspec
          simp only [Bool.not_eq_true] at h2
          simp only [h2, Bool.false_eq_true, ↓reduceIte] at hspec
          rw [Bool.and_comm]
          cases hspec with
          | inl h => simp only [decide_eq_false h, Bool.false_and]
          | inr h => simp only [decide_eq_false h, Bool.and_false]



/-- All diameterIncreasing encodings for an edge are satisfied -/
lemma encodeDiameterIncreasingForEdge_complete {n : Nat} (σ : Assignment n)
    (i j : Fin n) (hij : i < j) (auxOffset : Nat)
    (σ' : Assignment n)
    (hedge : ∀ a b (h : a < b), σ' (.edge a b h) = σ (.edge a b h))
    (hcn : ∀ a b c (hab : a < b), c ≠ a → c ≠ b →
           σ' (.aux (auxOffset + commonNeighborIndex n a b c hab)) =
           commonNeighborSem σ a b c)
    (hdi : ∀ k dir, k ≠ i → k ≠ j →
           σ' (.aux (auxOffset + diameterIncreasingIndex n i j k hij dir)) =
           diameterIncreasingSem σ i j k dir) :
    CNF.eval σ' (encodeDiameterIncreasingForEdge n i j hij auxOffset) = true := by
  unfold encodeDiameterIncreasingForEdge
  rw [CNF_eval_flatMap]
  rw [List.all_eq_true]
  intro k hk
  simp only [otherVertices, List.mem_filter, List.mem_finRange, true_and,
             Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨hki, hkj⟩ := hk
  rw [CNF_eval_append', Bool.and_eq_true]
  exact ⟨encodeDiameterIncreasingVar_complete σ i j k hij ⟨hki, hkj⟩ true auxOffset
           σ' hedge hcn (hdi k true hki hkj),
         encodeDiameterIncreasingVar_complete σ i j k hij ⟨hki, hkj⟩ false auxOffset
           σ' hedge hcn (hdi k false hki hkj)⟩

/-! ### Criticality Encoding (KEY LEMMAS) -/

/-- Key lemma: for any edge in a D2C graph, the criticality clause is satisfied.
    This is the heart of the completeness proof.

    For each edge (i,j), we must satisfy:
      ¬edge(i,j) ∨ noCommonNeighbor[(i,j)] ∨ ∃(k,dir): diameterIncreasing[(i,j,k,dir)]

    If edge(i,j) is true (which it is, since we're iterating over edges), then:
    - Either i,j have no common neighbor (noCommonNeighbor is true), OR
    - By criticality, removing (i,j) breaks diameter for some pair, which means
      some diameterIncreasing variable is true -/
lemma encodeCriticalityClause_complete {n : Nat} (σ : Assignment n)
    (i j : Fin n) (hij : i < j) (auxOffset : Nat)
    (hD2C : IsDiameter2Critical (PropGraph.fromAssignment σ).toSimpleGraph)
    (σ' : Assignment n)
    (hedge : ∀ a b (h : a < b), σ' (.edge a b h) = σ (.edge a b h))
    (hncn : σ' (.aux (auxOffset + noCommonNeighborIndex n i j hij)) =
            noCommonNeighborSem σ i j)
    (hdi : ∀ k dir, k ≠ i → k ≠ j →
           σ' (.aux (auxOffset + diameterIncreasingIndex n i j k hij dir)) =
           diameterIncreasingSem σ i j k dir) :
    Clause.eval σ' (encodeCriticalityClause n i j hij auxOffset) = true := by
  unfold encodeCriticalityClause
  simp only [Clause.eval, List.any_append, List.any_cons, List.any_nil, Bool.or_false,
             Literal.eval, Literal.neg, Literal.pos, Bool.or_eq_true]

  cases hEdge : σ (.edge i j hij) with
  | false =>
    left; left
    rw [hedge i j hij, hEdge]
    rfl
  | true =>
    let G := (PropGraph.fromAssignment σ).toSimpleGraph
    have hAdj : G.Adj i j := by
      rw [PropGraph_adj_iff_edge']
      exact hEdge

    cases hNCN : noCommonNeighborSem σ i j with
    | true =>
      left; right
      simp only [hncn, hNCN, beq_self_eq_true]
    | false =>
      have hCrit := hD2C.2 i j hAdj
      obtain ⟨v1, v2, hv_ne, hv_not_adj, hv_no_cn⟩ := hCrit


      simp only [noCommonNeighborSem, List.all_eq_false] at hNCN
      obtain ⟨cn, hcn_mem, hcn_val⟩ := hNCN
      simp only [Bool.not_eq_true] at hcn_val
      have hcn_true : commonNeighborSem σ i j cn = true := by
        cases h : commonNeighborSem σ i j cn with
        | true => rfl
        | false =>
          simp only [h, Bool.not_false] at hcn_val
          exact hcn_val.symm
      simp only [commonNeighborSem, Bool.and_eq_true, decide_eq_true_eq] at hcn_true
      obtain ⟨hAdj_i_cn, hAdj_j_cn⟩ := hcn_true


      have hcn_ne_i : cn ≠ i := fun h => G.loopless i (h ▸ hAdj_i_cn)
      have hcn_ne_j : cn ≠ j := fun h => G.loopless j (h ▸ hAdj_j_cn)

      have hNotIJ : ¬((v1 = i ∧ v2 = j) ∨ (v1 = j ∧ v2 = i)) := by
        intro hIJ
        apply hv_no_cn
        use cn
        rcases hIJ with ⟨hv1i, hv2j⟩ | ⟨hv1j, hv2i⟩
        · -- v1 = i, v2 = j
          constructor
          · -- (G.deleteEdges {s(i,j)}).Adj v1 cn = (G.deleteEdges {s(i,j)}).Adj i cn
            rw [hv1i]
            rw [SimpleGraph.deleteEdges_adj]
            constructor
            · exact hAdj_i_cn
            · -- s(i, cn) ≠ s(i, j)
              intro h
              have heq : s(i, cn) = s(i, j) := h
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨_, hcnj⟩ | ⟨_, hcni⟩
              · exact hcn_ne_j hcnj
              · exact hcn_ne_i hcni
          · -- (G.deleteEdges {s(i,j)}).Adj cn v2 = (G.deleteEdges {s(i,j)}).Adj cn j
            rw [hv2j]
            rw [SimpleGraph.deleteEdges_adj]
            constructor
            · exact G.symm hAdj_j_cn
            · -- s(cn, j) ≠ s(i, j)
              intro h
              have heq : s(cn, j) = s(i, j) := h
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨hcni, _⟩ | ⟨hcnj, _⟩
              · exact hcn_ne_i hcni
              · exact hcn_ne_j hcnj
        · -- v1 = j, v2 = i
          constructor
          · -- (G.deleteEdges {s(i,j)}).Adj v1 cn = (G.deleteEdges {s(i,j)}).Adj j cn
            rw [hv1j]
            rw [SimpleGraph.deleteEdges_adj]
            constructor
            · exact hAdj_j_cn
            · intro h
              have heq : s(j, cn) = s(i, j) := h
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨hji, _⟩ | ⟨_, hcni⟩
              · exact (Fin.lt_irrefl i (hji ▸ hij)).elim
              · exact hcn_ne_i hcni
          · -- (G.deleteEdges {s(i,j)}).Adj cn v2 = (G.deleteEdges {s(i,j)}).Adj cn i
            rw [hv2i]
            rw [SimpleGraph.deleteEdges_adj]
            constructor
            · exact G.symm hAdj_i_cn
            · intro h
              have heq : s(cn, i) = s(i, j) := h
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨hcni, _⟩ | ⟨hcnj, _⟩
              · exact hcn_ne_i hcni
              · exact hcn_ne_j hcnj

      have hIntersect : v1 = i ∨ v1 = j ∨ v2 = i ∨ v2 = j := by
        by_contra h
        push_neg at h
        obtain ⟨hv1_ne_i, hv1_ne_j, hv2_ne_i, hv2_ne_j⟩ := h
        have hD2 := hD2C.1 v1 v2 hv_ne
        rcases hD2 with hAdj_v1v2 | ⟨m, hAdj_v1m, hAdj_mv2⟩
        · -- v1 and v2 are adjacent in G
          apply hv_not_adj
          rw [SimpleGraph.deleteEdges_adj]
          constructor
          · exact hAdj_v1v2
          · intro h
            have heq : s(v1, v2) = s(i, j) := h
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨hv1i, hv2j⟩ | ⟨hv1j, hv2i⟩
            · exact hv1_ne_i hv1i
            · exact hv1_ne_j hv1j
        · -- v1 and v2 have common neighbor m in G
          apply hv_no_cn
          use m
          constructor
          · rw [SimpleGraph.deleteEdges_adj]
            constructor
            · exact hAdj_v1m
            · intro h
              have heq : s(v1, m) = s(i, j) := h
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨hv1i, _⟩ | ⟨hv1j, _⟩
              · exact hv1_ne_i hv1i
              · exact hv1_ne_j hv1j
          · rw [SimpleGraph.deleteEdges_adj]
            constructor
            · exact hAdj_mv2
            · intro h
              have heq : s(m, v2) = s(i, j) := h
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨_, hv2j⟩ | ⟨_, hv2i⟩
              · exact hv2_ne_j hv2j
              · exact hv2_ne_i hv2i

      right
      rw [List.any_flatMap, List.any_eq_true]

      rcases hIntersect with hv1i | hv1j | hv2i | hv2j
      · -- Case v1 = i: critical pair is (i, v2), check if v2 = j (contradiction) or v2 ∉ {i,j}
        obtain rfl := hv1i.symm  -- Substitute v1 with i
        have hv2_ne_j : v2 ≠ j := fun h => hNotIJ (Or.inl ⟨rfl, h⟩)
        have hv2_ne_i : v2 ≠ i := hv_ne.symm
        use v2
        constructor
        · simp only [otherVertices, List.mem_filter, List.mem_finRange, true_and,
                     Bool.and_eq_true, ne_eq]
          constructor
          · push_neg
            apply decide_eq_true
            exact hv2_ne_i
          · push_neg
            apply decide_eq_true
            exact hv2_ne_j
        · simp only [List.any_cons, List.any_nil, Bool.or_false, Literal.eval,
                     Bool.or_eq_true]
          right  -- choose the second literal (direction false)
          rw [hdi v2 false hv2_ne_i hv2_ne_j]
          unfold diameterIncreasingSem
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
                     decide_eq_false_iff_not, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
                     Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq]
          constructor
          · have hNotAdj_i_v2 : ¬G.Adj i v2 := by
              intro hadj
              apply hv_not_adj
              rw [SimpleGraph.deleteEdges_adj]
              constructor
              · exact hadj
              · intro h
                have heq : s(i, v2) = s(i, j) := h
                rw [Sym2.eq_iff] at heq
                rcases heq with ⟨_, hv2j⟩ | ⟨_, hv2i⟩
                · exact hv2_ne_j hv2j
                · exact hv2_ne_i hv2i
            have hD2_i_v2 := hD2C.1 i v2 hv2_ne_i.symm
            rcases hD2_i_v2 with hAdj_direct | ⟨m, hAdj_im, hAdj_mv2⟩
            · exact (hNotAdj_i_v2 hAdj_direct).elim
            · by_cases hm_eq_j : m = j
              · constructor
                · exact
                  (SimpleGraph.adj_congr_of_sym2 (PropGraph.fromAssignment σ).toSimpleGraph
                        (congrArg Sym2.mk (congrFun (congrArg Prod.mk hm_eq_j) v2))).mp
                    hAdj_mv2
                · exact hNotAdj_i_v2
              · by_cases hm_eq_i : m = i
                · exact (G.loopless i (hm_eq_i ▸ hAdj_im)).elim
                · -- Path i-m-v2 survives in G \ {(i,j)}
                  exfalso
                  apply hv_no_cn
                  use m
                  constructor
                  · rw [SimpleGraph.deleteEdges_adj]
                    constructor
                    · exact hAdj_im
                    · intro h
                      have heq : s(i, m) = s(i, j) := h
                      rw [Sym2.eq_iff] at heq
                      rcases heq with ⟨_, hmj⟩ | ⟨_, hmi⟩
                      · exact hm_eq_j hmj
                      · exact hm_eq_i hmi
                  · rw [SimpleGraph.deleteEdges_adj]
                    constructor
                    · exact hAdj_mv2
                    · intro h
                      have heq : s(m, v2) = s(i, j) := h
                      rw [Sym2.eq_iff] at heq
                      rcases heq with ⟨hmi, _⟩ | ⟨hmj, _⟩
                      · exact hm_eq_i hmi
                      · exact hm_eq_j hmj
          · intro x _
            by_cases hxi : x = i
            · left; left; left; exact hxi
            · by_cases hxj : x = j
              · left; left; right; exact hxj
              · by_cases hxv2 : x = v2
                · left; right; exact hxv2
                · right
                  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
                  by_contra h
                  push_neg at h
                  obtain ⟨hAdj_ix, hAdj_v2x⟩ := h
                  apply hv_no_cn
                  use x
                  constructor
                  · rw [SimpleGraph.deleteEdges_adj]
                    constructor
                    · exact hAdj_ix
                    · intro h
                      have heq : s(i, x) = s(i, j) := h
                      rw [Sym2.eq_iff] at heq
                      rcases heq with ⟨_, hxj'⟩ | ⟨_, hxi'⟩
                      · exact hxj hxj'
                      · exact hxi hxi'
                  · rw [SimpleGraph.deleteEdges_adj]
                    constructor
                    · exact G.symm hAdj_v2x
                    · intro h
                      have heq : s(x, v2) = s(i, j) := h
                      rw [Sym2.eq_iff] at heq
                      rcases heq with ⟨hxi', _⟩ | ⟨hxj', _⟩
                      · exact hxi hxi'
                      · exact hxj hxj'

      · -- Case v1 = j: critical pair is (j, v2)
        obtain rfl := hv1j.symm  -- Substitute v1 with j
        have hv2_ne_i : v2 ≠ i := fun h => hNotIJ (Or.inr ⟨rfl, h⟩)
        have hv2_ne_j : v2 ≠ j := hv_ne.symm
        use v2
        constructor
        · simp only [otherVertices, List.mem_filter, List.mem_finRange, true_and,
                     Bool.and_eq_true, ne_eq]
          constructor
          · push_neg
            apply decide_eq_true
            exact hv2_ne_i
          · push_neg
            apply decide_eq_true
            exact hv2_ne_j
        · -- Direction true: (v1,v2) = (i,j), checks pair (j, k)
          simp only [List.any_cons, List.any_nil, Bool.or_false, Literal.eval,
                     Bool.or_eq_true]
          left  -- choose the first literal (direction true)
          rw [hdi v2 true hv2_ne_i hv2_ne_j]
          unfold diameterIncreasingSem
          simp only [↓reduceIte, Bool.and_eq_true,
                     decide_eq_false_iff_not, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
                     Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq]
          constructor
          · -- G.Adj i v2
            have hNotAdj_j_v2 : ¬G.Adj j v2 := by
              intro hadj
              apply hv_not_adj
              rw [SimpleGraph.deleteEdges_adj]
              constructor
              · exact hadj
              · intro h
                have heq : s(j, v2) = s(i, j) := h
                rw [Sym2.eq_iff] at heq
                rcases heq with ⟨hji, _⟩ | ⟨hjj, _⟩
                · exact (Fin.lt_irrefl i (hji ▸ hij)).elim
                · (expose_names; exact hv2_ne_i right)
            have hD2_j_v2 := hD2C.1 j v2 hv2_ne_j.symm
            rcases hD2_j_v2 with hAdj_direct | ⟨m, hAdj_jm, hAdj_mv2⟩
            · exact (hNotAdj_j_v2 hAdj_direct).elim
            · by_cases hm_eq_i : m = i
              · constructor
                · exact
                  (SimpleGraph.adj_congr_of_sym2 (PropGraph.fromAssignment σ).toSimpleGraph
                        (congrArg Sym2.mk (congrFun (congrArg Prod.mk hm_eq_i) v2))).mp
                    hAdj_mv2
                · exact hNotAdj_j_v2
              · by_cases hm_eq_j : m = j
                · exact (G.loopless j (hm_eq_j ▸ hAdj_jm)).elim
                · exfalso
                  apply hv_no_cn
                  use m
                  constructor
                  · rw [SimpleGraph.deleteEdges_adj]
                    constructor
                    · exact hAdj_jm
                    · intro h
                      have heq : s(j, m) = s(i, j) := h
                      rw [Sym2.eq_iff] at heq
                      rcases heq with ⟨hji, _⟩ | ⟨hjj, _⟩
                      · exact (Fin.lt_irrefl i (hji ▸ hij)).elim
                      · (expose_names; exact hm_eq_i right)
                  · rw [SimpleGraph.deleteEdges_adj]
                    constructor
                    · exact hAdj_mv2
                    · intro h
                      have heq : s(m, v2) = s(i, j) := h
                      rw [Sym2.eq_iff] at heq
                      rcases heq with ⟨hmi, _⟩ | ⟨hmj, _⟩
                      · exact hm_eq_i hmi
                      · exact hm_eq_j hmj
          · intro x _
            by_cases hxi : x = i
            · left; left; left; exact hxi
            · by_cases hxj : x = j
              · left; left; right; exact hxj
              · by_cases hxv2 : x = v2
                · left; right; exact hxv2
                · right
                  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
                  by_contra h
                  push_neg at h
                  obtain ⟨hAdj_jx, hAdj_v2x⟩ := h
                  apply hv_no_cn
                  use x
                  constructor
                  · rw [SimpleGraph.deleteEdges_adj]
                    constructor
                    · exact hAdj_jx
                    · intro h
                      have heq : s(j, x) = s(i, j) := h
                      rw [Sym2.eq_iff] at heq
                      rcases heq with ⟨hji, _⟩ | ⟨_, hxi'⟩
                      · exact (Fin.lt_irrefl i (hji ▸ hij)).elim
                      · exact hxi hxi'
                  · rw [SimpleGraph.deleteEdges_adj]
                    constructor
                    · exact G.symm hAdj_v2x
                    · intro h
                      have heq : s(x, v2) = s(i, j) := h
                      rw [Sym2.eq_iff] at heq
                      rcases heq with ⟨hxi', _⟩ | ⟨hxj', _⟩
                      · exact hxi hxi'
                      · exact hxj hxj'

      · -- Case v2 = i: critical pair is (v1, i)
        obtain rfl := hv2i.symm  -- Substitute v2 with i
        have hv1_ne_j : v1 ≠ j := fun h => hNotIJ (Or.inr ⟨h, rfl⟩)
        have hv1_ne_i : v1 ≠ i := hv_ne
        use v1
        constructor
        · simp only [otherVertices, List.mem_filter, List.mem_finRange, true_and,
                     Bool.and_eq_true, ne_eq]
          constructor
          · apply decide_eq_true; exact hv_ne
          · apply decide_eq_true; exact hv1_ne_j
        · -- Direction false: (v1,v2) = (j,i), checks pair (i, k) = (i, v1)
          simp only [List.any_cons, List.any_nil, Bool.or_false, Literal.eval,
                     Bool.or_eq_true]
          right
          rw [hdi v1 false hv1_ne_i hv1_ne_j]
          unfold diameterIncreasingSem
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
                     decide_eq_false_iff_not, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
                     Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq]
          constructor
          · -- G.Adj j v1
            have hNotAdj_i_v1 : ¬G.Adj i v1 := by
              intro hadj
              apply hv_not_adj
              rw [SimpleGraph.deleteEdges_adj]
              constructor
              · exact G.symm hadj
              · intro h
                have heq : s(v1, i) = s(i, j) := h
                rw [Sym2.eq_iff] at heq
                rcases heq with ⟨hv1i, _⟩ | ⟨hv1j, _⟩
                · exact hv1_ne_i hv1i
                · exact hv1_ne_j hv1j
            have hD2_v1_i := hD2C.1 v1 i hv1_ne_i
            rcases hD2_v1_i with hAdj_direct | ⟨m, hAdj_v1m, hAdj_mi⟩
            · exact (hNotAdj_i_v1 (G.symm hAdj_direct)).elim
            · by_cases hm_eq_j : m = j
              · constructor
                · exact
                  (SimpleGraph.adj_congr_of_sym2 (PropGraph.fromAssignment σ).toSimpleGraph
                        (congrArg Sym2.mk (congrFun (congrArg Prod.mk hm_eq_j) v1))).mp
                    (id (SimpleGraph.adj_symm (PropGraph.fromAssignment σ).toSimpleGraph hAdj_v1m))
                · exact hNotAdj_i_v1
              · by_cases hm_eq_i : m = i
                · exact (G.loopless i (hm_eq_i ▸ hAdj_mi)).elim
                · exfalso
                  apply hv_no_cn
                  use m
                  constructor
                  · rw [SimpleGraph.deleteEdges_adj]
                    constructor
                    · exact hAdj_v1m
                    · intro h
                      have heq : s(v1, m) = s(i, j) := h
                      rw [Sym2.eq_iff] at heq
                      rcases heq with ⟨hv1i, _⟩ | ⟨hv1j, _⟩
                      · exact hv1_ne_i hv1i
                      · exact hv1_ne_j hv1j
                  · rw [SimpleGraph.deleteEdges_adj]
                    constructor
                    · exact hAdj_mi
                    · intro h
                      have heq : s(m, i) = s(i, j) := h
                      rw [Sym2.eq_iff] at heq
                      rcases heq with ⟨hmi, _⟩ | ⟨hmj, _⟩
                      · exact hm_eq_i hmi
                      · exact hm_eq_j hmj
          · intro x _
            by_cases hxi : x = i
            · left; left; left; exact hxi
            · by_cases hxj : x = j
              · left; left; right; exact hxj
              · by_cases hxv1 : x = v1
                · left; right; exact hxv1
                · right
                  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
                  by_contra h
                  push_neg at h
                  obtain ⟨hAdj_ix, hAdj_v1x⟩ := h
                  apply hv_no_cn
                  use x
                  constructor
                  · rw [SimpleGraph.deleteEdges_adj]
                    constructor
                    · exact hAdj_v1x
                    · intro h
                      have heq : s(v1, x) = s(i, j) := h
                      rw [Sym2.eq_iff] at heq
                      rcases heq with ⟨hv1i, _⟩ | ⟨hv1j, _⟩
                      · exact hv1_ne_i hv1i
                      · exact hv1_ne_j hv1j
                  · rw [SimpleGraph.deleteEdges_adj]
                    constructor
                    · exact G.symm hAdj_ix
                    · intro h
                      have heq : s(x, i) = s(i, j) := h
                      rw [Sym2.eq_iff] at heq
                      rcases heq with ⟨hxi', _⟩ | ⟨hxj', _⟩
                      · exact hxi hxi'
                      · exact hxj hxj'

      · -- Case v2 = j: critical pair is (v1, j)
        obtain rfl := hv2j.symm  -- Substitute v2 with j
        have hv1_ne_i : v1 ≠ i := fun h => hNotIJ (Or.inl ⟨h, rfl⟩)
        have hv1_ne_j : v1 ≠ j := hv_ne
        use v1
        constructor
        · simp only [otherVertices, List.mem_filter, List.mem_finRange, true_and,
                     Bool.and_eq_true, ne_eq]
          constructor
          · apply decide_eq_true; exact hv1_ne_i
          · apply decide_eq_true; exact hv1_ne_j
        · -- Direction true: (v1,v2) = (i,j), checks pair (j, k) = (j, v1)
          simp only [List.any_cons, List.any_nil, Bool.or_false, Literal.eval,
                     Bool.or_eq_true]
          left
          rw [hdi v1 true hv1_ne_i hv1_ne_j]
          unfold diameterIncreasingSem
          simp only [↓reduceIte, Bool.and_eq_true,
                     decide_eq_false_iff_not, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
                     Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_true_eq]
          constructor
          · -- G.Adj i v1
            have hNotAdj_j_v1 : ¬G.Adj j v1 := by
              intro hadj
              apply hv_not_adj
              rw [SimpleGraph.deleteEdges_adj]
              constructor
              · exact G.symm hadj
              · intro h
                have heq : s(v1, j) = s(i, j) := h
                rw [Sym2.eq_iff] at heq
                rcases heq with ⟨hv1i, _⟩ | ⟨hv1j, _⟩
                · exact hv1_ne_i hv1i
                · exact hv1_ne_j hv1j
            have hD2_v1_j := hD2C.1 v1 j hv1_ne_j
            rcases hD2_v1_j with hAdj_direct | ⟨m, hAdj_v1m, hAdj_mj⟩
            · exact (hNotAdj_j_v1 (G.symm hAdj_direct)).elim
            · by_cases hm_eq_i : m = i
              · constructor
                · exact
                  (SimpleGraph.adj_congr_of_sym2 (PropGraph.fromAssignment σ).toSimpleGraph
                        (congrArg Sym2.mk (congrFun (congrArg Prod.mk hm_eq_i) v1))).mp
                    (id (SimpleGraph.adj_symm (PropGraph.fromAssignment σ).toSimpleGraph hAdj_v1m))
                · exact hNotAdj_j_v1
              · by_cases hm_eq_j : m = j
                · exact (G.loopless j (hm_eq_j ▸ hAdj_mj)).elim
                · exfalso
                  apply hv_no_cn
                  use m
                  constructor
                  · rw [SimpleGraph.deleteEdges_adj]
                    constructor
                    · exact hAdj_v1m
                    · intro h
                      have heq : s(v1, m) = s(i, j) := h
                      rw [Sym2.eq_iff] at heq
                      rcases heq with ⟨hv1i, _⟩ | ⟨hv1j, _⟩
                      · exact hv1_ne_i hv1i
                      · exact hv1_ne_j hv1j
                  · rw [SimpleGraph.deleteEdges_adj]
                    constructor
                    · exact hAdj_mj
                    · intro h
                      have heq : s(m, j) = s(i, j) := h
                      rw [Sym2.eq_iff] at heq
                      rcases heq with ⟨hmi, _⟩ | ⟨hmj, _⟩
                      · exact hm_eq_i hmi
                      · exact hm_eq_j hmj
          · intro x _
            by_cases hxi : x = i
            · left; left; left; exact hxi
            · by_cases hxj : x = j
              · left; left; right; exact hxj
              · by_cases hxv1 : x = v1
                · left; right; exact hxv1
                · right
                  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
                  by_contra h
                  push_neg at h
                  obtain ⟨hAdj_jx, hAdj_v1x⟩ := h
                  apply hv_no_cn
                  use x
                  constructor
                  · rw [SimpleGraph.deleteEdges_adj]
                    constructor
                    · exact hAdj_v1x
                    · intro h
                      have heq : s(v1, x) = s(i, j) := h
                      rw [Sym2.eq_iff] at heq
                      rcases heq with ⟨hv1i, _⟩ | ⟨hv1j, _⟩
                      · exact hv1_ne_i hv1i
                      · exact hv1_ne_j hv1j
                  · rw [SimpleGraph.deleteEdges_adj]
                    constructor
                    · exact G.symm hAdj_jx
                    · intro h
                      have heq : s(x, j) = s(i, j) := h
                      rw [Sym2.eq_iff] at heq
                      rcases heq with ⟨hxi', _⟩ | ⟨hxj', _⟩
                      · exact hxi hxi'
                      · exact hxj hxj'

/-- All criticality clauses are satisfied -/
lemma encodeCriticality_complete {n : Nat} (σ : Assignment n) (auxOffset : Nat)
    (hD2C : IsDiameter2Critical (PropGraph.fromAssignment σ).toSimpleGraph)
    (σ' : Assignment n)
    (hedge : ∀ a b (h : a < b), σ' (.edge a b h) = σ (.edge a b h))
    (hcn : ∀ i j k (hij : i < j), k ≠ i → k ≠ j →
           σ' (.aux (auxOffset + commonNeighborIndex n i j k hij)) =
           commonNeighborSem σ i j k)
    (hncn : ∀ i j (hij : i < j),
            σ' (.aux (auxOffset + noCommonNeighborIndex n i j hij)) =
            noCommonNeighborSem σ i j)
    (hdi : ∀ i j k (hij : i < j) dir, k ≠ i → k ≠ j →
           σ' (.aux (auxOffset + diameterIncreasingIndex n i j k hij dir)) =
           diameterIncreasingSem σ i j k dir) :
    CNF.eval σ' (encodeCriticality n auxOffset) = true := by
  unfold encodeCriticality
  rw [CNF_eval_append', Bool.and_eq_true]
  constructor
  · -- diVarClauses: all diameterIncreasing variable definitions
    rw [CNF_eval_flatMap, List.all_eq_true]
    intro ⟨i, j⟩ _
    by_cases hij : i < j
    · simp only [hij, ↓reduceDIte]
      exact encodeDiameterIncreasingForEdge_complete σ i j hij auxOffset σ' hedge hcn
        (fun k dir hki hkj => hdi i j k hij dir hki hkj)
    · simp only [hij, ↓reduceDIte, CNF.eval, List.all_nil]
  · -- critClauses: all criticality clauses
    rw [CNF.eval, List.all_eq_true]
    intro c hc
    rw [List.mem_filterMap] at hc
    obtain ⟨⟨i, j⟩, _, hc_eq⟩ := hc
    by_cases hij : i < j
    · simp only [hij, ↓reduceDIte, Option.some.injEq] at hc_eq
      rw [← hc_eq]
      exact encodeCriticalityClause_complete σ i j hij auxOffset hD2C σ' hedge
        (hncn i j hij) (fun k dir hki hkj => hdi i j k hij dir hki hkj)
    · simp only [hij, ↓reduceDIte] at hc_eq
      exact Option.noConfusion hc_eq

/-! ### D2C Encoding (combines all D2C components) -/

/-- The complete D2C encoding is satisfied by a witness for a D2C graph -/
lemma encodeDiameter2Critical_complete {n : Nat} (σ : Assignment n) (auxOffset : Nat)
    (hD2C : IsDiameter2Critical (PropGraph.fromAssignment σ).toSimpleGraph)
    (σ' : Assignment n)
    (hedge : ∀ a b (h : a < b), σ' (.edge a b h) = σ (.edge a b h))
    (hcn : ∀ i j k (hij : i < j), k ≠ i → k ≠ j →
           σ' (.aux (auxOffset + commonNeighborIndex n i j k hij)) =
           commonNeighborSem σ i j k)
    (hncn : ∀ i j (hij : i < j),
            σ' (.aux (auxOffset + noCommonNeighborIndex n i j hij)) =
            noCommonNeighborSem σ i j)
    (hdi : ∀ i j k (hij : i < j) dir, k ≠ i → k ≠ j →
           σ' (.aux (auxOffset + diameterIncreasingIndex n i j k hij dir)) =
           diameterIncreasingSem σ i j k dir) :
    CNF.eval σ' (encodeDiameter2Critical n auxOffset) = true := by
  unfold encodeDiameter2Critical
  rw [CNF_eval_append', CNF_eval_append', CNF_eval_append', Bool.and_eq_true,
      Bool.and_eq_true, Bool.and_eq_true]
  have hD2 : IsDiameter2 (PropGraph.fromAssignment σ).toSimpleGraph := hD2C.1
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · -- encodeAllCommonNeighbors
    exact encodeAllCommonNeighbors_complete σ auxOffset σ' hedge hcn
  · -- encodeAllNoCommonNeighbors
    exact encodeAllNoCommonNeighbors_complete σ auxOffset σ' hcn hncn
  · -- encodeDiameter2
    exact encodeDiameter2_complete σ auxOffset hD2 σ' hedge hcn
  · -- encodeCriticality
    exact encodeCriticality_complete σ auxOffset hD2C σ' hedge hcn hncn hdi

/-! ### Non-Bipartite Encoding -/

/-- A single nonBipartiteWitness variable encoding is satisfied -/
lemma encodeNonBipartiteWitnessVar_complete {n : Nat} (σ : Assignment n)
    (u v : Fin n) (huv : u < v) (hu0 : 0 < u.val) (auxOffset : Nat)
    (σ' : Assignment n)
    (hedge : ∀ a b (h : a < b), σ' (.edge a b h) = σ (.edge a b h))
    (hnbw : σ' (.aux (auxOffset + nonBipartiteWitnessIndex n u v huv hu0)) =
            nonBipartiteWitnessSem σ u v hu0) :
    CNF.eval σ' (encodeNonBipartiteWitnessVar n u v huv hu0 auxOffset) = true := by
  unfold encodeNonBipartiteWitnessVar
  simp only [CNF.eval, List.all_cons, List.all_nil, Bool.and_true]

  have hv0_lt_u : (⟨0, Nat.lt_of_lt_of_le hu0 (Nat.le_of_lt u.isLt)⟩ : Fin n) < u := hu0
  have hv0_lt_v : (⟨0, Nat.lt_of_lt_of_le hu0 (Nat.le_of_lt u.isLt)⟩ : Fin n) < v :=
    Nat.lt_trans hu0 huv

  simp only [dif_pos hv0_lt_u, dif_pos hv0_lt_v]

  simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
             Literal.eval, Literal.neg, Literal.pos, hnbw]

  unfold nonBipartiteWitnessSem
  simp only [PropGraph.toSimpleGraph, PropGraph.fromAssignment, huv, dif_pos hv0_lt_u,
             dif_pos hv0_lt_v, ↓reduceDIte]

  simp only [hedge]

  cases hUV : σ (.edge u v huv) <;>
  cases h0U : σ (.edge ⟨0, _⟩ u hv0_lt_u) <;>
  cases h0V : σ (.edge ⟨0, _⟩ v hv0_lt_v) <;>
  simp_all

/-- All nonBipartiteWitness variable encodings are satisfied -/
lemma encodeNonBipartiteWitnesses_complete {n : Nat} (σ : Assignment n) (auxOffset : Nat)
    (σ' : Assignment n)
    (hedge : ∀ a b (h : a < b), σ' (.edge a b h) = σ (.edge a b h))
    (hnbw : ∀ u v (huv : u < v) (hu0 : 0 < u.val),
            σ' (.aux (auxOffset + nonBipartiteWitnessIndex n u v huv hu0)) =
            nonBipartiteWitnessSem σ u v hu0) :
    CNF.eval σ' (encodeNonBipartiteWitnesses n auxOffset) = true := by
  unfold encodeNonBipartiteWitnesses
  rw [CNF_eval_flatMap]
  simp only [List.all_eq_true]
  intro ⟨u, v⟩ _huv_mem
  by_cases huv : u < v
  · simp only [huv, ↓reduceDIte]
    by_cases hu0 : 0 < u.val
    · simp only [hu0, ↓reduceDIte]
      exact encodeNonBipartiteWitnessVar_complete σ u v huv hu0 auxOffset σ' hedge (hnbw u v huv hu0)
    · simp only [hu0, ↓reduceDIte, CNF.eval, List.all_nil]
  · simp only [huv, ↓reduceDIte, CNF.eval, List.all_nil]

/-- The first neighborhood witness variable encoding is satisfied when the witness variable
    is set to its semantic value -/
lemma encodeFirstNeighborhoodWitnessVar_complete {n : Nat} (σ : Assignment n)
    (x y : Fin n) (hxy : x < y) (hx0 : 0 < x.val) (auxOffset : Nat)
    (σ' : Assignment n)
    (hedge : ∀ a b (h : a < b), σ' (.edge a b h) = σ (.edge a b h))
    (hfnw : σ' (.aux (auxOffset + firstNeighborhoodWitnessIndex n x y hxy hx0)) =
            firstNeighborhoodWitnessSem σ x y hx0) :
    CNF.eval σ' (encodeFirstNeighborhoodWitnessVar n x y hxy hx0 auxOffset) = true := by
  unfold encodeFirstNeighborhoodWitnessVar
  simp only [CNF.eval, List.all_cons, List.all_nil, Bool.and_true]

  have hv0_lt_x : (⟨0, Nat.lt_of_lt_of_le hx0 (Nat.le_of_lt x.isLt)⟩ : Fin n) < x := hx0
  have hv0_lt_y : (⟨0, Nat.lt_of_lt_of_le hx0 (Nat.le_of_lt x.isLt)⟩ : Fin n) < y :=
    Nat.lt_trans hx0 hxy

  simp only [dif_pos hv0_lt_x, dif_pos hv0_lt_y]

  simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
             Literal.eval, Literal.neg, Literal.pos, hfnw]

  unfold firstNeighborhoodWitnessSem
  simp only [PropGraph.toSimpleGraph, PropGraph.fromAssignment, hxy, dif_pos hv0_lt_x,
             dif_pos hv0_lt_y, ↓reduceDIte]

  simp only [hedge]

  cases hXY : σ (.edge x y hxy) <;>
  cases h0X : σ (.edge ⟨0, _⟩ x hv0_lt_x) <;>
  cases h0Y : σ (.edge ⟨0, _⟩ y hv0_lt_y) <;>
  simp_all

/-- The first neighborhood witnesses encoding is satisfied when all witness variables
    are set to their semantic values -/
lemma encodeFirstNeighborhoodWitnesses_complete {n : Nat} (σ : Assignment n) (auxOffset : Nat)
    (σ' : Assignment n)
    (hedge : ∀ a b (h : a < b), σ' (.edge a b h) = σ (.edge a b h))
    (hfnw : ∀ x y (hxy : x < y) (hx0 : 0 < x.val),
            σ' (.aux (auxOffset + firstNeighborhoodWitnessIndex n x y hxy hx0)) =
            firstNeighborhoodWitnessSem σ x y hx0) :
    CNF.eval σ' (encodeFirstNeighborhoodWitnesses n auxOffset) = true := by
  unfold encodeFirstNeighborhoodWitnesses
  rw [CNF_eval_flatMap]
  simp only [List.all_eq_true]
  intro ⟨x, y⟩ _hxy_mem
  by_cases hxy : x < y
  · simp only [hxy, ↓reduceDIte]
    by_cases hx0 : 0 < x.val
    · simp only [hx0, ↓reduceDIte]
      exact encodeFirstNeighborhoodWitnessVar_complete σ x y hxy hx0 auxOffset σ' hedge (hfnw x y hxy hx0)
    · simp only [hx0, ↓reduceDIte, CNF.eval, List.all_nil]
  · simp only [hxy, ↓reduceDIte, CNF.eval, List.all_nil]

/-- The existence clause is satisfied if there's a non-bipartite witness -/
lemma encodeNonBipartiteClause_complete {n : Nat} (σ : Assignment n) (auxOffset : Nat)
    (hn : 2 < n)
    (hWit : HasNonBipartiteWitness (PropGraph.fromAssignment σ).toSimpleGraph ⟨0, Nat.lt_trans Nat.zero_lt_two hn⟩)
    (σ' : Assignment n)
    (hnbw : ∀ u v (huv : u < v) (hu0 : 0 < u.val),
            σ' (.aux (auxOffset + nonBipartiteWitnessIndex n u v huv hu0)) =
            nonBipartiteWitnessSem σ u v hu0) :
    CNF.eval σ' (encodeNonBipartiteClause n auxOffset) = true := by
  obtain ⟨u, w, h0u, huw, hNot0u, hNot0w, hAdjuw⟩ := hWit

  unfold encodeNonBipartiteClause
  simp only [CNF.eval]

  have hWitSem : nonBipartiteWitnessSem σ u w h0u = true := by
    unfold nonBipartiteWitnessSem
    have hv0_lt_u : (⟨0, Nat.lt_trans Nat.zero_lt_two hn⟩ : Fin n) < u := h0u
    have hv0_lt_w : (⟨0, Nat.lt_trans Nat.zero_lt_two hn⟩ : Fin n) < w := Nat.lt_trans h0u huw
    simp only [PropGraph.toSimpleGraph, PropGraph.fromAssignment, huw, dif_pos hv0_lt_u,
               dif_pos hv0_lt_w, ↓reduceDIte]
    have hAdj' : σ (.edge u w huw) = true := by
      simp only [PropGraph.toSimpleGraph, PropGraph.fromAssignment, huw, ↓reduceDIte] at hAdjuw
      exact hAdjuw
    have hNot0u' : σ (.edge ⟨0, _⟩ u hv0_lt_u) = false := by
      simp only [PropGraph.toSimpleGraph, PropGraph.fromAssignment, dif_pos hv0_lt_u] at hNot0u
      rw [← Bool.not_eq_true]; exact hNot0u
    have hNot0w' : σ (.edge ⟨0, _⟩ w hv0_lt_w) = false := by
      simp only [PropGraph.toSimpleGraph, PropGraph.fromAssignment, dif_pos hv0_lt_w] at hNot0w
      rw [← Bool.not_eq_true]; exact hNot0w
    simp only [hAdj', hNot0u', hNot0w']
    decide

  have hPairMem : (u, w) ∈ nonBipartitePairs n := by
    unfold nonBipartitePairs
    rw [List.mem_flatten]
    refine ⟨((List.finRange n).filter (u < ·)).map fun v => (u, v), ?_, ?_⟩
    · rw [List.mem_filterMap]
      refine ⟨u, List.mem_finRange u, ?_⟩
      simp only [h0u, ↓reduceDIte]
    · rw [List.mem_map]
      refine ⟨w, ?_, rfl⟩
      rw [List.mem_filter]
      exact ⟨List.mem_finRange w, decide_eq_true huw⟩


  have h0u' : 0 < u.val := h0u

  let mkLit : Fin n × Fin n → Option (Literal (PropVar n)) := fun (u', v') =>
    if huv : u' < v' then
      if hu0' : 0 < u'.val then
        some (Literal.pos (PropVar.aux (auxOffset + nonBipartiteWitnessIndex n u' v' huv hu0')))
      else none
    else none

  have hLitMem : Literal.pos (PropVar.aux (auxOffset + nonBipartiteWitnessIndex n u w huw h0u')) ∈
      (nonBipartitePairs n).filterMap mkLit := by
    rw [List.mem_filterMap]
    refine ⟨(u, w), hPairMem, ?_⟩
    simp only [mkLit, huw, h0u', ↓reduceDIte]

  have hLitTrue : Literal.eval σ' (Literal.pos (PropVar.aux (auxOffset + nonBipartiteWitnessIndex n u w huw h0u'))) = true := by
    simp only [Literal.eval, Literal.pos, beq_iff_eq]
    rw [hnbw u w huw h0u']
    exact hWitSem

  have hNotEmpty : ((nonBipartitePairs n).filterMap mkLit).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff]
    exact List.ne_nil_of_mem hLitMem


  have hClauseTrueSecond : Clause.eval σ' ((nonBipartitePairs n).filterMap mkLit) = true := by
    unfold Clause.eval
    rw [List.any_eq_true]
    exact ⟨_, hLitMem, hLitTrue⟩

  let mkLitFirst : Fin n × Fin n → Option (Literal (PropVar n)) := fun (x', y') =>
    if hxy : x' < y' then
      if hx0' : 0 < x'.val then
        some (Literal.pos (PropVar.aux (auxOffset + firstNeighborhoodWitnessIndex n x' y' hxy hx0')))
      else none
    else none

  have hClauseTrue : Clause.eval σ' ((nonBipartitePairs n).filterMap mkLit ++
      (firstNeighborhoodPairs n).filterMap mkLitFirst) = true := by
    unfold Clause.eval
    rw [List.any_append, Bool.or_eq_true]
    left
    unfold Clause.eval at hClauseTrueSecond
    exact hClauseTrueSecond

  have hNotEmptyFull : ((nonBipartitePairs n).filterMap mkLit ++
      (firstNeighborhoodPairs n).filterMap mkLitFirst).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff]
    intro h
    have hne := List.ne_nil_of_mem hLitMem
    have : (nonBipartitePairs n).filterMap mkLit = [] := (List.append_eq_nil_iff.mp h).1
    exact hne this

  rw [if_neg]
  · simp only [List.all_cons, List.all_nil, Bool.and_true]
    exact hClauseTrue
  · -- Goal: ¬ isEmpty = true, equivalent to isEmpty = false
    simp only [Bool.not_eq_true]
    exact hNotEmptyFull


/-- The complete non-bipartite encoding is satisfied -/
lemma encodeNonBipartite_complete {n : Nat} (σ : Assignment n) (auxOffset : Nat)
    (hn : 2 < n)
    (hWit : HasNonBipartiteWitness (PropGraph.fromAssignment σ).toSimpleGraph ⟨0, Nat.lt_trans Nat.zero_lt_two hn⟩)
    (σ' : Assignment n)
    (hedge : ∀ a b (h : a < b), σ' (.edge a b h) = σ (.edge a b h))
    (hnbw : ∀ u v (huv : u < v) (hu0 : 0 < u.val),
            σ' (.aux (auxOffset + nonBipartiteWitnessIndex n u v huv hu0)) =
            nonBipartiteWitnessSem σ u v hu0)
    (hfnw : ∀ x y (hxy : x < y) (hx0 : 0 < x.val),
            σ' (.aux (auxOffset + firstNeighborhoodWitnessIndex n x y hxy hx0)) =
            firstNeighborhoodWitnessSem σ x y hx0) :
    CNF.eval σ' (encodeNonBipartite n auxOffset) = true := by
  unfold encodeNonBipartite
  rw [CNF_eval_append', CNF_eval_append', Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨⟨encodeNonBipartiteWitnesses_complete σ auxOffset σ' hedge hnbw,
          encodeFirstNeighborhoodWitnesses_complete σ auxOffset σ' hedge hfnw⟩,
         encodeNonBipartiteClause_complete σ auxOffset hn hWit σ' hnbw⟩

/-- The existence clause is satisfied if there's a first neighborhood witness (triangle through 0) -/
lemma encodeNonBipartiteClause_complete_firstNeighborhood {n : Nat} (σ : Assignment n) (auxOffset : Nat)
    (hn : 2 < n)
    (hWit : HasFirstNeighborhoodWitness (PropGraph.fromAssignment σ).toSimpleGraph ⟨0, Nat.lt_trans Nat.zero_lt_two hn⟩)
    (σ' : Assignment n)
    (hfnw : ∀ x y (hxy : x < y) (hx0 : 0 < x.val),
            σ' (.aux (auxOffset + firstNeighborhoodWitnessIndex n x y hxy hx0)) =
            firstNeighborhoodWitnessSem σ x y hx0) :
    CNF.eval σ' (encodeNonBipartiteClause n auxOffset) = true := by
  obtain ⟨x, y, h0x, hxy, hAdj0x, hAdj0y, hAdjxy⟩ := hWit

  unfold encodeNonBipartiteClause
  simp only [CNF.eval]

  have hWitSem : firstNeighborhoodWitnessSem σ x y h0x = true := by
    unfold firstNeighborhoodWitnessSem
    have hv0_lt_x : (⟨0, Nat.lt_trans Nat.zero_lt_two hn⟩ : Fin n) < x := h0x
    have hv0_lt_y : (⟨0, Nat.lt_trans Nat.zero_lt_two hn⟩ : Fin n) < y := Nat.lt_trans h0x hxy
    simp only [PropGraph.toSimpleGraph, PropGraph.fromAssignment, hxy, dif_pos hv0_lt_x,
               dif_pos hv0_lt_y, ↓reduceDIte]
    have hAdj0x' : σ (.edge ⟨0, _⟩ x hv0_lt_x) = true := by
      simp only [PropGraph.toSimpleGraph, PropGraph.fromAssignment, dif_pos hv0_lt_x] at hAdj0x
      exact hAdj0x
    have hAdj0y' : σ (.edge ⟨0, _⟩ y hv0_lt_y) = true := by
      simp only [PropGraph.toSimpleGraph, PropGraph.fromAssignment, dif_pos hv0_lt_y] at hAdj0y
      exact hAdj0y
    have hAdjxy' : σ (.edge x y hxy) = true := by
      simp only [PropGraph.toSimpleGraph, PropGraph.fromAssignment, hxy, ↓reduceDIte] at hAdjxy
      exact hAdjxy
    simp only [hAdj0x', hAdj0y', hAdjxy']
    decide

  have hPairMem : (x, y) ∈ firstNeighborhoodPairs n := by
    unfold firstNeighborhoodPairs nonBipartitePairs
    rw [List.mem_flatten]
    refine ⟨((List.finRange n).filter (x < ·)).map fun v => (x, v), ?_, ?_⟩
    · rw [List.mem_filterMap]
      refine ⟨x, List.mem_finRange x, ?_⟩
      simp only [h0x, ↓reduceDIte]
    · rw [List.mem_map]
      refine ⟨y, ?_, rfl⟩
      rw [List.mem_filter]
      exact ⟨List.mem_finRange y, decide_eq_true hxy⟩

  let mkLitSecond : Fin n × Fin n → Option (Literal (PropVar n)) := fun (u', v') =>
    if huv : u' < v' then
      if hu0' : 0 < u'.val then
        some (Literal.pos (PropVar.aux (auxOffset + nonBipartiteWitnessIndex n u' v' huv hu0')))
      else none
    else none

  let mkLitFirst : Fin n × Fin n → Option (Literal (PropVar n)) := fun (x', y') =>
    if hxy' : x' < y' then
      if hx0' : 0 < x'.val then
        some (Literal.pos (PropVar.aux (auxOffset + firstNeighborhoodWitnessIndex n x' y' hxy' hx0')))
      else none
    else none

  have hLitMem : Literal.pos (PropVar.aux (auxOffset + firstNeighborhoodWitnessIndex n x y hxy h0x)) ∈
      (firstNeighborhoodPairs n).filterMap mkLitFirst := by
    rw [List.mem_filterMap]
    refine ⟨(x, y), hPairMem, ?_⟩
    simp only [mkLitFirst, hxy, h0x, ↓reduceDIte]

  have hLitTrue : Literal.eval σ' (Literal.pos (PropVar.aux (auxOffset + firstNeighborhoodWitnessIndex n x y hxy h0x))) = true := by
    simp only [Literal.eval, Literal.pos, beq_iff_eq]
    rw [hfnw x y hxy h0x]
    exact hWitSem

  have hClauseTrueFirst : Clause.eval σ' ((firstNeighborhoodPairs n).filterMap mkLitFirst) = true := by
    unfold Clause.eval
    rw [List.any_eq_true]
    exact ⟨_, hLitMem, hLitTrue⟩

  have hClauseTrue : Clause.eval σ' ((nonBipartitePairs n).filterMap mkLitSecond ++
      (firstNeighborhoodPairs n).filterMap mkLitFirst) = true := by
    unfold Clause.eval
    rw [List.any_append, Bool.or_eq_true]
    right
    unfold Clause.eval at hClauseTrueFirst
    exact hClauseTrueFirst

  have hNotEmptyFull : ((nonBipartitePairs n).filterMap mkLitSecond ++
      (firstNeighborhoodPairs n).filterMap mkLitFirst).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff]
    intro h
    have hne := List.ne_nil_of_mem hLitMem
    have : (firstNeighborhoodPairs n).filterMap mkLitFirst = [] := (List.append_eq_nil_iff.mp h).2
    exact hne this

  rw [if_neg]
  · simp only [List.all_cons, List.all_nil, Bool.and_true]
    exact hClauseTrue
  · simp only [Bool.not_eq_true]
    exact hNotEmptyFull

/-- The complete non-bipartite encoding is satisfied with a first neighborhood witness -/
lemma encodeNonBipartite_complete_firstNeighborhood {n : Nat} (σ : Assignment n) (auxOffset : Nat)
    (hn : 2 < n)
    (hWit : HasFirstNeighborhoodWitness (PropGraph.fromAssignment σ).toSimpleGraph ⟨0, Nat.lt_trans Nat.zero_lt_two hn⟩)
    (σ' : Assignment n)
    (hedge : ∀ a b (h : a < b), σ' (.edge a b h) = σ (.edge a b h))
    (hnbw : ∀ u v (huv : u < v) (hu0 : 0 < u.val),
            σ' (.aux (auxOffset + nonBipartiteWitnessIndex n u v huv hu0)) =
            nonBipartiteWitnessSem σ u v hu0)
    (hfnw : ∀ x y (hxy : x < y) (hx0 : 0 < x.val),
            σ' (.aux (auxOffset + firstNeighborhoodWitnessIndex n x y hxy hx0)) =
            firstNeighborhoodWitnessSem σ x y hx0) :
    CNF.eval σ' (encodeNonBipartite n auxOffset) = true := by
  unfold encodeNonBipartite
  rw [CNF_eval_append', CNF_eval_append', Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨⟨encodeNonBipartiteWitnesses_complete σ auxOffset σ' hedge hnbw,
          encodeFirstNeighborhoodWitnesses_complete σ auxOffset σ' hedge hfnw⟩,
         encodeNonBipartiteClause_complete_firstNeighborhood σ auxOffset hn hWit σ' hfnw⟩

/-! ### Edge Count Encoding -/

/-- Edge count computed from graph equals length of true edge variables.
    Both count pairs (i,j) with i < j where σ(.edge i j) = true. -/
lemma edgeCount_eq_countP (σ : Assignment n) :
    edgeCount (PropGraph.fromAssignment σ).toSimpleGraph =
    ((allEdgeVars n).map σ).countP id := by
  unfold edgeCount EdgeCount Constraint.EdgeCount allEdgeVars allPairs
  rw [List.length_flatMap]
  rw [List.countP_map]
  rw [List.countP_filterMap]
  rw [List.countP_flatten]
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply]
  rw [List.filter_filter]
  rw [← List.countP_eq_length_filter]
  rw [List.countP_map]
  rw [← List.countP_filter]
  apply List.countP_congr
  intro j hj_mem
  simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hj_mem
  simp only [Function.comp_apply]
  simp only [hj_mem, dite_true, Option.map_some, Option.getD_some, decide_eq_true_eq]
  constructor
  · intro hadj
    simp only [PropGraph.toSimpleGraph, PropGraph.fromAssignment, hj_mem, dite_true] at hadj
    exact hadj
  · intro hσ
    simp only [PropGraph.toSimpleGraph, PropGraph.fromAssignment, hj_mem, dite_true]
    exact hσ

/-- All edge variables are edge variables (trivial but needed for encodeAtLeastK_complete) -/
lemma allEdgeVars_all_edge (n : Nat) :
    ∀ v ∈ allEdgeVars n, ∃ i j h, v = PropVar.edge i j h := by
  intro v hv
  simp only [allEdgeVars, List.mem_filterMap] at hv
  obtain ⟨⟨i, j⟩, _, hv_eq⟩ := hv
  by_cases h : i < j
  · simp only [h, ↓reduceDIte, Option.some.injEq] at hv_eq
    exact ⟨i, j, h, hv_eq.symm⟩
  · simp only [h, ↓reduceDIte] at hv_eq
    exact Option.noConfusion hv_eq

/-- The edge count encoding is complete: if edge count ≥ m, the CNF is satisfiable -/
lemma encodeMinEdges_complete {n : Nat} (σ : Assignment n) (m auxOffset : Nat)
    (hEdges : edgeCount (PropGraph.fromAssignment σ).toSimpleGraph ≥ m) :
    ∃ σ', (∀ i j h, σ' (.edge i j h) = σ (.edge i j h)) ∧
          (∀ idx, idx < auxOffset → σ' (.aux idx) = false) ∧
          CNF.eval σ' (encodeMinEdges n m auxOffset).1 = true := by
  unfold encodeMinEdges

  have hcount : ((allEdgeVars n).map σ).countP id ≥ m := by
    rw [← edgeCount_eq_countP]
    exact hEdges

  obtain ⟨σ', hagree_vars, hsat⟩ := encodeAtLeastK_complete σ (allEdgeVars n) m auxOffset
    hcount (allEdgeVars_all_edge n)

  use fun v => match v with
    | .edge i j h => σ (.edge i j h)
    | .aux idx => if idx < auxOffset then false else σ' (.aux idx)

  refine ⟨?_, ?_, ?_⟩
  · -- Agree on edge vars
    intro i j h
    rfl
  · -- Aux vars below auxOffset are false
    intro idx hidx
    simp only [hidx, ↓reduceIte]
  · -- CNF satisfaction
    have hagree_edge : ∀ v ∈ allEdgeVars n,
        (fun v => match v with
          | .edge i j h => σ (.edge i j h)
          | .aux idx => if idx < auxOffset then false else σ' (.aux idx)) v = σ' v := by
      intro v hv
      obtain ⟨i, j, h, hv_eq⟩ := allEdgeVars_all_edge n v hv
      subst hv_eq
      simp only
      symm
      exact hagree_vars (.edge i j h) hv

    rw [CNF.eval_eq_of_agree _ σ' _ ?hagree_all]
    · -- Our witness agrees with σ' on CNF vars, so use hsat
      exact hsat
    case hagree_all =>
      intro c hc lit hlit
      match hv : Literal.var lit with
      | .edge i j h =>
        have hmem : PropVar.edge i j h ∈ allEdgeVars n := by
          simp only [allEdgeVars, List.mem_filterMap, allPairs]
          refine ⟨(i, j), ?_, ?_⟩
          · rw [List.mem_flatten]
            refine ⟨List.map (fun j => (i, j)) (List.filter (fun x => decide (i < x)) (List.finRange n)), ?_, ?_⟩
            · simp only [List.mem_map, List.mem_finRange, true_and]
              exact ⟨i, rfl⟩
            · simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
              exact ⟨j, h, rfl⟩
          · simp only [h, ↓reduceDIte]
        have := hagree_edge (.edge i j h) hmem
        simp only at this
        exact this
      | .aux idx =>
        have hbounds := aux_in_encodeAtLeastK (allEdgeVars n) m auxOffset
          (allEdgeVars_all_edge n) c hc lit hlit idx hv
        simp only [not_lt.mpr hbounds.1, ↓reduceIte]

/-! ## Witness Combination -/

/-- Combine two witnesses that agree on edges and use disjoint aux var ranges -/
def combineWitnesses (σ₁ σ₂ : Assignment n) (boundary : Nat) : Assignment n := fun v =>
  match v with
  | .edge i j h => σ₁ (.edge i j h)  -- Both agree on edges, use σ₁
  | .aux idx => if idx < boundary then σ₁ (.aux idx) else σ₂ (.aux idx)

/-- Combined witness agrees on edges with first witness -/
lemma combineWitnesses_edge (σ₁ σ₂ : Assignment n) (boundary : Nat)
    (i j : Fin n) (h : i < j) :
    combineWitnesses σ₁ σ₂ boundary (.edge i j h) = σ₁ (.edge i j h) := by
  simp only [combineWitnesses]

/-- Combined witness uses first witness's aux vars below boundary -/
lemma combineWitnesses_aux_low (σ₁ σ₂ : Assignment n) (boundary : Nat)
    (idx : Nat) (hidx : idx < boundary) :
    combineWitnesses σ₁ σ₂ boundary (.aux idx) = σ₁ (.aux idx) := by
  simp only [combineWitnesses, hidx, ↓reduceIte]

/-- Combined witness uses second witness's aux vars at/above boundary -/
lemma combineWitnesses_aux_high (σ₁ σ₂ : Assignment n) (boundary : Nat)
    (idx : Nat) (hidx : ¬(idx < boundary)) :
    combineWitnesses σ₁ σ₂ boundary (.aux idx) = σ₂ (.aux idx) := by
  simp only [combineWitnesses, hidx, ↓reduceIte]

/-- CNF evaluation is preserved when witnesses agree on relevant variables -/
lemma CNF_eval_eq_of_agree_on_vars (σ₁ σ₂ : Assignment n) (cnf : CNF (PropVar n))
    (hagree : ∀ v, v ∈ (cnf.flatMap fun c => c.map Prod.fst) → σ₁ v = σ₂ v) :
    CNF.eval σ₁ cnf = CNF.eval σ₂ cnf := by
  simp only [CNF.eval]
  induction cnf with
  | nil => rfl
  | cons c cnf ih =>
    simp only [List.all_cons, List.flatMap_cons] at *
    have heq_c : Clause.eval σ₁ c = Clause.eval σ₂ c := by
      simp only [Clause.eval]
      induction c with
      | nil => rfl
      | cons l c ih_c =>
        simp only [List.any_cons, List.map_cons] at *
        congr 1
        · -- Show Literal.eval σ₁ l = Literal.eval σ₂ l
          simp only [Literal.eval]
          have hv : σ₁ l.fst = σ₂ l.fst := hagree l.fst (by
            simp only [List.mem_append, List.mem_cons, List.mem_map]
            left; left; trivial)
          rw [hv]
        · -- IH for rest of clause
          apply ih_c
          intro v hv
          apply hagree
          simp only [List.mem_append, List.mem_cons, List.mem_map] at *
          rcases hv with ⟨a, ha, rfl⟩ | hv
          · left; right; exact ⟨a, ha, rfl⟩
          · right; exact hv
    have heq_rest : cnf.all (Clause.eval σ₁) = cnf.all (Clause.eval σ₂) := by
      apply ih
      intro v hv
      apply hagree
      simp only [List.mem_append]
      right
      exact hv
    rw [heq_c, heq_rest]

/-! ## Combined D2C + NonBipartite Completeness -/

/-- Helper: pairIdx is always < pairCount (local copy for aux_range proofs) -/
private lemma pairIdx_lt_pairCount' {n : Nat} (i j : Fin n) (hij : i < j) :
    i.val * (2 * n - i.val - 1) / 2 + (j.val - i.val - 1) < n * (n - 1) / 2 := by
  have hi : i.val < n := i.isLt
  have hj : j.val < n := j.isLt
  have hn2 : n ≥ 2 := by omega
  have hi' : i.val ≤ n - 2 := by omega
  have hj' : j.val ≤ n - 1 := by omega
  have h_bound1 : 2 * n ≥ i.val + 1 := by omega
  have h_bound2 : j.val ≥ i.val + 1 := by omega
  have h_bound3 : n ≥ 1 := by omega

  have h_goal_int : (i.val : Int) * (2 * n - i.val - 1) + 2 * (j.val - i.val - 1) < (n : Int) * (n - 1) := by
    nlinarith [sq_nonneg (i.val : Int), sq_nonneg (n - i.val - 1 : Int), sq_nonneg (n - j.val : Int)]

  have h_cast1 : ((2 * n - i.val - 1 : Nat) : Int) = (2 * n : Int) - i.val - 1 := by
    have : 2 * n - i.val - 1 = 2 * n - (i.val + 1) := by omega
    simp only [this, Nat.cast_sub h_bound1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
    ring
  have h_cast2 : ((j.val - i.val - 1 : Nat) : Int) = (j.val : Int) - i.val - 1 := by
    have : j.val - i.val - 1 = j.val - (i.val + 1) := by omega
    simp only [this, Nat.cast_sub h_bound2, Nat.cast_add, Nat.cast_one]
    ring
  have h_cast3 : ((n - 1 : Nat) : Int) = (n : Int) - 1 := by
    rw [Nat.cast_sub h_bound3, Nat.cast_one]

  have h_lhs_cast : ((i.val * (2 * n - i.val - 1) + 2 * (j.val - i.val - 1) : Nat) : Int) =
                    (i.val : Int) * (2 * n - i.val - 1) + 2 * (j.val - i.val - 1) := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h_cast1, h_cast2]
  have h_rhs_cast : ((n * (n - 1) : Nat) : Int) = (n : Int) * (n - 1) := by
    simp only [Nat.cast_mul, h_cast3]

  have h_casted : ((i.val * (2 * n - i.val - 1) + 2 * (j.val - i.val - 1) : Nat) : Int) < ((n * (n - 1) : Nat) : Int) := by
    rw [h_lhs_cast, h_rhs_cast]
    exact h_goal_int

  have h_numerator : i.val * (2 * n - i.val - 1) + 2 * (j.val - i.val - 1) < n * (n - 1) := by
    exact_mod_cast h_casted

  have h_lhs_even : 2 ∣ i.val * (2 * n - i.val - 1) := by
    have h_cases : i.val % 2 = 0 ∨ i.val % 2 = 1 := Nat.mod_two_eq_zero_or_one i.val
    rcases h_cases with h_even | h_odd
    · have hi_even : 2 ∣ i.val := Nat.dvd_of_mod_eq_zero h_even
      exact Nat.dvd_trans hi_even (Nat.dvd_mul_right i.val _)
    · have h_other : (2 * n - i.val - 1) % 2 = 0 := by omega
      have h_other_even : 2 ∣ (2 * n - i.val - 1) := Nat.dvd_of_mod_eq_zero h_other
      rw [Nat.mul_comm]
      exact Nat.dvd_trans h_other_even (Nat.dvd_mul_right _ _)

  have h_rhs_even : 2 ∣ n * (n - 1) := by
    have h_cases : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
    rcases h_cases with h_even | h_odd
    · have hn_even : 2 ∣ n := Nat.dvd_of_mod_eq_zero h_even
      exact Nat.dvd_trans hn_even (Nat.dvd_mul_right n _)
    · have h_other : (n - 1) % 2 = 0 := by omega
      have h_other_even : 2 ∣ (n - 1) := Nat.dvd_of_mod_eq_zero h_other
      rw [Nat.mul_comm]
      exact Nat.dvd_trans h_other_even (Nat.dvd_mul_right _ _)

  have h_div : i.val * (2 * n - i.val - 1) / 2 + (j.val - i.val - 1) < n * (n - 1) / 2 := by
    have hdiv_eq : (i.val * (2 * n - i.val - 1) + 2 * (j.val - i.val - 1)) / 2 =
                   i.val * (2 * n - i.val - 1) / 2 + (j.val - i.val - 1) := by
      rw [Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
    have h2 : (i.val * (2 * n - i.val - 1) + 2 * (j.val - i.val - 1)) / 2 < n * (n - 1) / 2 :=
      Nat.div_lt_div_of_lt_of_dvd h_rhs_even h_numerator
    rw [hdiv_eq] at h2
    exact h2
  exact h_div

/-- Helper: kIdx is always < n - 2 (local copy) -/
private lemma kIdx_lt_n_minus_2' {n : Nat} (i j k : Fin n) (hij : i < j) (hki : k ≠ i) (hkj : k ≠ j) :
    (if k.val < i.val then k.val else if k.val < j.val then k.val - 1 else k.val - 2) < n - 2 := by
  have hi : i.val < n := i.isLt
  have hj : j.val < n := j.isLt
  have hk : k.val < n := k.isLt
  have hij' : i.val < j.val := hij
  have hki' : k.val ≠ i.val := fun h => hki (Fin.ext h)
  have hkj' : k.val ≠ j.val := fun h => hkj (Fin.ext h)
  by_cases hki'' : k.val < i.val
  · simp only [hki'', ↓reduceIte]; omega
  · simp only [hki'', ↓reduceIte]
    by_cases hkj'' : k.val < j.val
    · simp only [hkj'', ↓reduceIte]; omega
    · simp only [hkj'', ↓reduceIte]; omega

/-- Helper: commonNeighborIndex < tripleCount (local copy) -/
private lemma commonNeighborIndex_lt_tripleCount' {n : Nat} (i j k : Fin n) (hij : i < j)
    (hki : k ≠ i) (hkj : k ≠ j) :
    commonNeighborIndex n i j k hij < tripleCount n := by
  unfold commonNeighborIndex tripleCount pairCount
  have hpair := pairIdx_lt_pairCount' i j hij
  have hkidx := kIdx_lt_n_minus_2' i j k hij hki hkj
  have hn : n ≥ 2 := by have := i.isLt; have := j.isLt; omega
  set pairIdx := i.val * (2 * n - i.val - 1) / 2 + (j.val - i.val - 1)
  set kIdx := if k.val < i.val then k.val else if k.val < j.val then k.val - 1 else k.val - 2
  have hpair_succ : pairIdx + 1 ≤ n * (n - 1) / 2 := by omega
  have h1 : pairIdx * (n - 2) + kIdx < (pairIdx + 1) * (n - 2) := by
    have heq : (pairIdx + 1) * (n - 2) = pairIdx * (n - 2) + 1 * (n - 2) := Nat.add_mul pairIdx 1 (n - 2)
    simp only [Nat.one_mul] at heq; omega
  have h2 : (pairIdx + 1) * (n - 2) ≤ n * (n - 1) / 2 * (n - 2) := Nat.mul_le_mul_right _ hpair_succ
  exact Nat.lt_of_lt_of_le h1 h2

/-- Helper: noCommonNeighborIndex < diameterIncreasingStart (local copy) -/
private lemma noCommonNeighborIndex_lt_diameterIncreasingStart' {n : Nat} (i j : Fin n) (hij : i < j) :
    noCommonNeighborIndex n i j hij < diameterIncreasingStart n := by
  unfold noCommonNeighborIndex diameterIncreasingStart pairCount
  have hpair := pairIdx_lt_pairCount' i j hij
  exact Nat.add_lt_add_left hpair (tripleCount n)

/-- Helper: diameterIncreasingIndex < nonBipartiteWitnessStart (local copy) -/
private lemma diameterIncreasingIndex_lt_nonBipartiteWitnessStart' {n : Nat} (i j k : Fin n)
    (hij : i < j) (hki : k ≠ i) (hkj : k ≠ j) (dir : Bool) :
    diameterIncreasingIndex n i j k hij dir < nonBipartiteWitnessStart n := by
  have hpair := pairIdx_lt_pairCount' i j hij
  have hkidx := kIdx_lt_n_minus_2' i j k hij hki hkj
  have hn : n ≥ 2 := by have := i.isLt; have := j.isLt; omega
  unfold diameterIncreasingIndex nonBipartiteWitnessStart diameterIncreasingStart pairCount tripleCount
  simp only
  let pairIdx := i.val * (2 * n - i.val - 1) / 2 + (j.val - i.val - 1)
  let stride := 2 * (n - 2)
  let kIdx := if k.val < i.val then k.val else if k.val < j.val then k.val - 1 else k.val - 2
  let dirOffset := if dir = true then 0 else n - 2
  have hdirOffset_bound : dirOffset ≤ n - 2 := by simp only [dirOffset]; cases dir <;> simp
  have hkIdx_bound : kIdx < n - 2 := hkidx
  have hdir_kIdx_bound : dirOffset + kIdx < stride := by simp only [dirOffset, stride] at *; omega
  have hpair_succ : pairIdx + 1 ≤ n * (n - 1) / 2 := by have : pairIdx < n * (n - 1) / 2 := hpair; omega
  have h1 : pairIdx * stride + (dirOffset + kIdx) < (pairIdx + 1) * stride := by
    have heq : (pairIdx + 1) * stride = pairIdx * stride + stride := by ring
    omega
  have h2 : (pairIdx + 1) * stride ≤ (n * (n - 1) / 2) * stride := Nat.mul_le_mul_right stride hpair_succ
  have hbound : pairIdx * stride + dirOffset + kIdx < n * (n - 1) / 2 * stride := by
    calc pairIdx * stride + dirOffset + kIdx
        = pairIdx * stride + (dirOffset + kIdx) := by ring
      _ < (pairIdx + 1) * stride := h1
      _ ≤ n * (n - 1) / 2 * stride := h2
  simp only [pairIdx, stride, kIdx, dirOffset] at hbound ⊢
  omega

/-- tripleCount ≤ murtySimonAuxCount (when n > 2, uses structure; when n ≤ 2, tripleCount = 0) -/
private lemma tripleCount_le_murtySimonAuxCount' (n : Nat) : tripleCount n ≤ murtySimonAuxCount n := by
  unfold murtySimonAuxCount
  split_ifs with hn
  · -- n ≤ 2: tripleCount n = 0 because (n - 2) = 0
    unfold tripleCount pairCount
    have h : n * (n - 1) / 2 * (n - 2) = 0 := by
      have h1 : n - 2 = 0 := by omega
      simp [h1]
    simp [h]
  · -- n > 2: tripleCount ≤ diameterIncreasingStart ≤ nonBipartiteWitnessStart ≤ firstNeighborhoodWitnessStart ≤ murtySimonAuxCount
    have h1 : tripleCount n ≤ diameterIncreasingStart n := by
      unfold diameterIncreasingStart; exact Nat.le_add_right _ _
    have h2 : diameterIncreasingStart n ≤ nonBipartiteWitnessStart n := by
      unfold nonBipartiteWitnessStart; exact Nat.le_add_right _ _
    have h3 : nonBipartiteWitnessStart n ≤ firstNeighborhoodWitnessStart n := by
      unfold firstNeighborhoodWitnessStart; exact Nat.le_add_right _ _
    exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans h3 (Nat.le_add_right _ _)))

/-- diameterIncreasingStart ≤ murtySimonAuxCount (only meaningful for n > 2) -/
private lemma diameterIncreasingStart_le_murtySimonAuxCount' (n : Nat) (hn : n > 2) :
    diameterIncreasingStart n ≤ murtySimonAuxCount n := by
  unfold murtySimonAuxCount
  simp only [↓reduceIte, Nat.not_le.mpr hn]
  have h1 : diameterIncreasingStart n ≤ nonBipartiteWitnessStart n := by
    unfold nonBipartiteWitnessStart; exact Nat.le_add_right _ _
  have h2 : nonBipartiteWitnessStart n ≤ firstNeighborhoodWitnessStart n := by
    unfold firstNeighborhoodWitnessStart; exact Nat.le_add_right _ _
  exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_add_right _ _))

/-- nonBipartiteWitnessStart ≤ murtySimonAuxCount (only meaningful for n > 2) -/
private lemma nonBipartiteWitnessStart_le_murtySimonAuxCount' (n : Nat) (hn : n > 2) :
    nonBipartiteWitnessStart n ≤ murtySimonAuxCount n := by
  unfold murtySimonAuxCount
  simp only [↓reduceIte, Nat.not_le.mpr hn]
  have h1 : nonBipartiteWitnessStart n ≤ firstNeighborhoodWitnessStart n := by
    unfold firstNeighborhoodWitnessStart; exact Nat.le_add_right _ _
  exact Nat.le_trans h1 (Nat.le_add_right _ _)

/-- Helper: pairIdx for nonBipartite pairs is always < (n-1)*(n-2)/2.
    Similar to pairIdx_lt_pairCount' but for pairs (u,v) with 0 < u < v < n. -/
private lemma nonBipartitePairIdx_lt_witnessCount {n : Nat} (hn : n > 2) (u v : Fin n)
    (huv : u < v) (hu0 : 0 < u.val) :
    (u.val - 1) * (2 * (n - 1) - (u.val - 1) - 1) / 2 + (v.val - u.val - 1) < (n - 1) * (n - 2) / 2 := by
  have hv : v.val < n := v.isLt
  have hu : u.val < n := u.isLt
  have huv' : u.val < v.val := huv
  have hn2 : n ≥ 3 := hn
  have hu_bound : u.val ≤ n - 1 := by omega
  have hv_bound : v.val ≤ n - 1 := by omega
  set uVal := u.val - 1 with huVal_def
  have huVal_bound : uVal ≤ n - 3 := by omega  -- since u < v < n, u ≤ n-2, so uVal ≤ n-3
  have h_no_underflow1 : 2 * (n - 1) ≥ uVal + 1 := by omega
  have h_no_underflow2 : v.val ≥ u.val + 1 := by omega

  have h_goal_int : (uVal : Int) * (2 * ((n : Int) - 1) - uVal - 1) + 2 * ((v.val : Int) - u.val - 1) < ((n : Int) - 1) * ((n : Int) - 2) := by
    set m : Int := (n : Int) - 1 with hm_def
    set r : Int := (uVal : Int) with hr_def
    set vInt : Int := (v.val : Int) with hv_def
    set uInt : Int := (u.val : Int) with hu_def
    have hm_pos : m ≥ 2 := by omega
    have hr_nonneg : r ≥ 0 := Nat.cast_nonneg uVal
    have hr_bound : r ≤ m - 2 := by omega  -- r = uVal ≤ n - 3 = m - 2
    have hv_bound : vInt ≤ m := by omega   -- v.val ≤ n - 1 = m
    have huv_bound : vInt > uInt := by omega
    have hu_rel : uInt = r + 1 := by simp only [hr_def, huVal_def]; omega
    have h_diff : m * (m - 1) - (r * (2 * m - r - 1) + 2 * (vInt - uInt - 1)) =
                  (m - r) * (m - r) - 3 * (m - r) + 4 + 2 * (m - vInt) := by
      simp only [hu_rel]; ring
    have h_quad_pos : (m - r) * (m - r) - 3 * (m - r) + 4 > 0 := by
      have hs_bound : m - r ≥ 2 := by omega
      nlinarith [sq_nonneg (m - r - 2)]
    have h_v_term_nonneg : 2 * (m - vInt) ≥ 0 := by omega
    have h_total_pos : m * (m - 1) - (r * (2 * m - r - 1) + 2 * (vInt - uInt - 1)) > 0 := by
      rw [h_diff]; linarith
    linarith

  have h_cast1 : ((2 * (n - 1) - uVal - 1 : Nat) : Int) = 2 * ((n : Int) - 1) - uVal - 1 := by
    have : 2 * (n - 1) - uVal - 1 = 2 * (n - 1) - (uVal + 1) := by omega
    simp only [this, Nat.cast_sub h_no_underflow1, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_sub (by omega : n ≥ 1), Nat.cast_add, Nat.cast_one]; ring
  have h_cast2 : ((v.val - u.val - 1 : Nat) : Int) = (v.val : Int) - u.val - 1 := by
    have : v.val - u.val - 1 = v.val - (u.val + 1) := by omega
    simp only [this, Nat.cast_sub h_no_underflow2, Nat.cast_add, Nat.cast_one]; ring
  have h_cast3 : ((n - 2 : Nat) : Int) = (n : Int) - 2 := by
    simp only [Nat.cast_sub (by omega : n ≥ 2), Nat.cast_ofNat]
  have h_cast4 : ((n - 1 : Nat) : Int) = (n : Int) - 1 := by
    simp only [Nat.cast_sub (by omega : n ≥ 1), Nat.cast_one]

  have h_lhs_cast : ((uVal * (2 * (n - 1) - uVal - 1) + 2 * (v.val - u.val - 1) : Nat) : Int) =
                    (uVal : Int) * (2 * ((n : Int) - 1) - uVal - 1) + 2 * ((v.val : Int) - u.val - 1) := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h_cast1, h_cast2]
  have h_rhs_cast : (((n - 1) * (n - 2) : Nat) : Int) = ((n : Int) - 1) * ((n : Int) - 2) := by
    simp only [Nat.cast_mul, h_cast3, h_cast4]

  have h_casted : ((uVal * (2 * (n - 1) - uVal - 1) + 2 * (v.val - u.val - 1) : Nat) : Int) <
                  (((n - 1) * (n - 2) : Nat) : Int) := by
    rw [h_lhs_cast, h_rhs_cast]
    exact h_goal_int

  have h_lt_nat : uVal * (2 * (n - 1) - uVal - 1) + 2 * (v.val - u.val - 1) < (n - 1) * (n - 2) := by
    exact_mod_cast h_casted

  have h_even_lhs : 2 ∣ uVal * (2 * (n - 1) - uVal - 1) := by
    have h_cases : uVal % 2 = 0 ∨ uVal % 2 = 1 := Nat.mod_two_eq_zero_or_one uVal
    rcases h_cases with h_even | h_odd
    · have huVal_even : 2 ∣ uVal := Nat.dvd_of_mod_eq_zero h_even
      exact Nat.dvd_trans huVal_even (Nat.dvd_mul_right uVal _)
    · have h_other_even : (2 * (n - 1) - uVal - 1) % 2 = 0 := by omega
      have h2_div : 2 ∣ (2 * (n - 1) - uVal - 1) := Nat.dvd_of_mod_eq_zero h_other_even
      exact Nat.dvd_trans h2_div (Nat.dvd_mul_left _ uVal)

  have h_even_rhs : 2 ∣ (n - 1) * (n - 2) := by
    have h_cases : (n - 1) % 2 = 0 ∨ (n - 1) % 2 = 1 := Nat.mod_two_eq_zero_or_one (n - 1)
    rcases h_cases with h_even | h_odd
    · have h_div : 2 ∣ (n - 1) := Nat.dvd_of_mod_eq_zero h_even
      exact Nat.dvd_trans h_div (Nat.dvd_mul_right (n - 1) _)
    · have h_other_even : (n - 2) % 2 = 0 := by omega
      have h2_div : 2 ∣ (n - 2) := Nat.dvd_of_mod_eq_zero h_other_even
      exact Nat.dvd_trans h2_div (Nat.dvd_mul_left _ (n - 1))

  have h_div_eq : (uVal * (2 * (n - 1) - uVal - 1)) / 2 + (v.val - u.val - 1) =
                  (uVal * (2 * (n - 1) - uVal - 1) + 2 * (v.val - u.val - 1)) / 2 := by
    have hmod : (uVal * (2 * (n - 1) - uVal - 1)) % 2 = 0 := Nat.mod_eq_zero_of_dvd h_even_lhs
    have hdiv : uVal * (2 * (n - 1) - uVal - 1) = 2 * (uVal * (2 * (n - 1) - uVal - 1) / 2) := by
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)]
    omega

  rw [h_div_eq]
  exact Nat.div_lt_div_of_lt_of_dvd h_even_rhs h_lt_nat

/-- nonBipartiteWitnessIndex < murtySimonAuxCount (for n > 2) -/
private lemma nonBipartiteWitnessIndex_lt_murtySimonAuxCount' {n : Nat} (hn : n > 2)
    (u v : Fin n) (huv : u < v) (hu0 : 0 < u.val) :
    nonBipartiteWitnessIndex n u v huv hu0 < murtySimonAuxCount n := by
  unfold nonBipartiteWitnessIndex murtySimonAuxCount
  simp only [Nat.not_le.mpr hn, ↓reduceIte]
  have hpairIdx_lt : (u.val - 1) * (2 * (n - 1) - (u.val - 1) - 1) / 2 + (v.val - u.val - 1) <
                     (n - 1) * (n - 2) / 2 := nonBipartitePairIdx_lt_witnessCount hn u v huv hu0
  have h1 : nonBipartiteWitnessStart n + ((u.val - 1) * (2 * (n - 1) - (u.val - 1) - 1) / 2 + (v.val - u.val - 1)) <
            nonBipartiteWitnessStart n + (n - 1) * (n - 2) / 2 := Nat.add_lt_add_left hpairIdx_lt _
  have h2 : nonBipartiteWitnessStart n + (n - 1) * (n - 2) / 2 = firstNeighborhoodWitnessStart n := by
    unfold firstNeighborhoodWitnessStart; rfl
  rw [h2] at h1
  exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)

/-- firstNeighborhoodWitnessIndex < murtySimonAuxCount (for n > 2) -/
private lemma firstNeighborhoodWitnessIndex_lt_murtySimonAuxCount' {n : Nat} (hn : n > 2)
    (x y : Fin n) (hxy : x < y) (hx0 : 0 < x.val) :
    firstNeighborhoodWitnessIndex n x y hxy hx0 < murtySimonAuxCount n := by
  unfold firstNeighborhoodWitnessIndex murtySimonAuxCount
  simp only [Nat.not_le.mpr hn, ↓reduceIte]
  apply Nat.add_lt_add_left
  exact nonBipartitePairIdx_lt_witnessCount hn x y hxy hx0

/-- Aux vars in encodeCommonNeighborVar have form auxOffset + commonNeighborIndex -/
private lemma encodeCommonNeighborVar_aux_form {n : Nat} (i j k : Fin n) (hij : i < j)
    (auxOffset : Nat) (idx : Nat)
    (hv : PropVar.aux idx ∈ (encodeCommonNeighborVar n i j k hij auxOffset).flatMap fun c => c.map Prod.fst) :
    idx = auxOffset + commonNeighborIndex n i j k hij := by
  unfold encodeCommonNeighborVar at hv
  split at hv
  · -- k = i || k = j case: empty list, contradiction
    simp only [List.flatMap_nil, List.not_mem_nil] at hv
  · -- k ≠ i ∧ k ≠ j case: the only aux var is cnVar
    rename_i hk
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hk
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
               List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
               List.mem_nil_iff, or_false, Literal.neg, Literal.pos] at hv
    simp only [edgeVar] at hv
    split_ifs at hv
    all_goals simp at hv
    · exact hv
    · exact hv
    · omega
    · exact hv
    · exact hv
    · omega
    · omega
    · omega
    · omega


/-- Aux vars in encodeAllCommonNeighbors have form auxOffset + commonNeighborIndex -/
private lemma encodeAllCommonNeighbors_aux_form {n : Nat} (auxOffset : Nat) (idx : Nat)
    (hv : PropVar.aux idx ∈ (encodeAllCommonNeighbors n auxOffset).flatMap fun c => c.map Prod.fst) :
    ∃ i j k, ∃ hij : i < j, k ≠ i ∧ k ≠ j ∧
      idx = auxOffset + commonNeighborIndex n i j k hij := by
  unfold encodeAllCommonNeighbors at hv
  simp only [List.mem_flatMap] at hv
  obtain ⟨clause, ⟨⟨i, j⟩, _, hclause_in⟩, hv_in_clause⟩ := hv
  split at hclause_in
  · rename_i hij
    simp only [List.mem_flatMap] at hclause_in
    obtain ⟨k, hk_in, hk_mem⟩ := hclause_in
    simp only [otherVertices, List.mem_filter, List.mem_finRange, true_and,
               Bool.and_eq_true, decide_eq_true_eq, ne_eq] at hk_in
    have hmem : PropVar.aux idx ∈ (encodeCommonNeighborVar n i j k hij auxOffset).flatMap fun c => c.map Prod.fst := by
      simp only [List.mem_flatMap]
      exact ⟨clause, hk_mem, hv_in_clause⟩
    have heq := encodeCommonNeighborVar_aux_form i j k hij auxOffset idx hmem
    exact ⟨i, j, k, hij, hk_in.1, hk_in.2, heq⟩
  · simp only [List.not_mem_nil] at hclause_in

/-- Aux vars in encodeNoCommonNeighborVar are commonNeighborIndex or noCommonNeighborIndex -/
private lemma encodeNoCommonNeighborVar_aux_form {n : Nat} (i j : Fin n) (hij : i < j)
    (auxOffset : Nat) (idx : Nat)
    (hv : PropVar.aux idx ∈ (encodeNoCommonNeighborVar n i j hij auxOffset).flatMap fun c => c.map Prod.fst) :
    (∃ k, k ≠ i ∧ k ≠ j ∧ idx = auxOffset + commonNeighborIndex n i j k hij) ∨
    idx = auxOffset + noCommonNeighborIndex n i j hij := by
  unfold encodeNoCommonNeighborVar at hv
  simp only [List.mem_flatMap, List.mem_map] at hv
  obtain ⟨clause, ⟨k, hk_in, rfl⟩, ⟨lit, hlit_in, heq⟩⟩ := hv
  simp only [otherVertices, List.mem_filter, List.mem_finRange, true_and,
             Bool.and_eq_true, decide_eq_true_eq, ne_eq] at hk_in
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Literal.neg] at hlit_in
  rcases hlit_in with rfl | rfl
  · -- lit = (cnVar, false), heq : cnVar = PropVar.aux idx
    left
    simp only [PropVar.aux.injEq] at heq
    exact ⟨k, hk_in.1, hk_in.2, heq.symm⟩
  · -- lit = (ncnVar, false), heq : ncnVar = PropVar.aux idx
    right
    simp only [PropVar.aux.injEq] at heq
    exact heq.symm

/-- Aux vars in encodeAllNoCommonNeighbors are commonNeighborIndex or noCommonNeighborIndex -/
private lemma encodeAllNoCommonNeighbors_aux_form {n : Nat} (auxOffset : Nat) (idx : Nat)
    (hv : PropVar.aux idx ∈ (encodeAllNoCommonNeighbors n auxOffset).flatMap fun c => c.map Prod.fst) :
    (∃ i j k, ∃ hij : i < j, k ≠ i ∧ k ≠ j ∧ idx = auxOffset + commonNeighborIndex n i j k hij) ∨
    (n > 2 ∧ ∃ i j, ∃ hij : i < j, idx = auxOffset + noCommonNeighborIndex n i j hij) := by
  unfold encodeAllNoCommonNeighbors at hv
  simp only [List.mem_flatMap] at hv
  obtain ⟨clause, ⟨⟨i, j⟩, _, hclause_in⟩, hv_in_clause⟩ := hv
  split at hclause_in
  · rename_i hij
    have hmem : PropVar.aux idx ∈ (encodeNoCommonNeighborVar n i j hij auxOffset).flatMap fun c => c.map Prod.fst := by
      simp only [List.mem_flatMap]
      exact ⟨clause, hclause_in, hv_in_clause⟩
    rcases encodeNoCommonNeighborVar_aux_form i j hij auxOffset idx hmem with ⟨k, hki, hkj, heq⟩ | heq
    · left
      exact ⟨i, j, k, hij, hki, hkj, heq⟩
    · right
      constructor
      · -- Prove n > 2 from the fact that clause came from the map over otherVertices
        simp only [encodeNoCommonNeighborVar, List.mem_map] at hclause_in
        obtain ⟨k, hk_in, _⟩ := hclause_in
        simp only [otherVertices, List.mem_filter, List.mem_finRange, true_and,
                   Bool.and_eq_true, decide_eq_true_eq] at hk_in
        have hi : i.val < n := i.isLt
        have hj : j.val < n := j.isLt
        have hk : k.val < n := k.isLt
        have hij' : i.val ≠ j.val := Fin.val_ne_of_ne (ne_of_lt hij)
        have hki' : k.val ≠ i.val := Fin.val_ne_of_ne hk_in.1
        have hkj' : k.val ≠ j.val := Fin.val_ne_of_ne hk_in.2
        omega
      · exact ⟨i, j, hij, heq⟩
  · simp only [List.not_mem_nil] at hclause_in

/-- Aux vars in encodeDiameter2Pair are commonNeighborIndex -/
private lemma encodeDiameter2Pair_aux_form {n : Nat} (i j : Fin n) (hij : i < j)
    (auxOffset : Nat) (idx : Nat)
    (hv : PropVar.aux idx ∈ (encodeDiameter2Pair n i j hij auxOffset).map Prod.fst) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ idx = auxOffset + commonNeighborIndex n i j k hij := by
  unfold encodeDiameter2Pair at hv
  simp only [List.map_cons, List.mem_cons, Literal.pos] at hv
  rcases hv with heq | hmem
  · -- heq : PropVar.edge i j hij = PropVar.aux idx - contradiction (discriminator)
    exact absurd heq.symm PropVar.noConfusion
  · -- hmem : PropVar.aux idx ∈ (map ... (map ...))
    simp only [List.map_map, List.mem_map] at hmem
    obtain ⟨k, hk_in, heq⟩ := hmem
    simp only [otherVertices, List.mem_filter, List.mem_finRange, true_and,
               Bool.and_eq_true, decide_eq_true_eq, Function.comp_apply] at hk_in heq
    simp only [PropVar.aux.injEq] at heq
    exact ⟨k, hk_in.1, hk_in.2, heq.symm⟩

/-- Aux vars in encodeDiameter2 are commonNeighborIndex -/
private lemma encodeDiameter2_aux_form {n : Nat} (auxOffset : Nat) (idx : Nat)
    (hv : PropVar.aux idx ∈ (encodeDiameter2 n auxOffset).flatMap fun c => c.map Prod.fst) :
    ∃ i j k, ∃ hij : i < j, k ≠ i ∧ k ≠ j ∧ idx = auxOffset + commonNeighborIndex n i j k hij := by
  unfold encodeDiameter2 at hv
  simp only [List.mem_flatMap, List.mem_filterMap] at hv
  obtain ⟨clause, ⟨⟨i, j⟩, _, hclause⟩, hv_in_clause⟩ := hv
  split at hclause
  · rename_i hij
    simp only [Option.some.injEq] at hclause
    rw [← hclause] at hv_in_clause
    have hform := encodeDiameter2Pair_aux_form i j hij auxOffset idx hv_in_clause
    obtain ⟨k, hki, hkj, heq⟩ := hform
    exact ⟨i, j, k, hij, hki, hkj, heq⟩
  · exact absurd hclause Option.noConfusion


/-- Aux vars in encodeCriticality are noCommonNeighborIndex, diameterIncreasingIndex, or commonNeighborIndex.
-/
private lemma encodeCriticality_aux_form {n : Nat} (hn : n > 2) (auxOffset : Nat) (idx : Nat)
    (hv : PropVar.aux idx ∈ (encodeCriticality n auxOffset).flatMap fun c => c.map Prod.fst) :
    (∃ i j k, ∃ hij : i < j, k ≠ i ∧ k ≠ j ∧ idx = auxOffset + commonNeighborIndex n i j k hij) ∨
    (n > 2 ∧ ∃ i j, ∃ hij : i < j, idx = auxOffset + noCommonNeighborIndex n i j hij) ∨
    (∃ i j k, ∃ hij : i < j, k ≠ i ∧ k ≠ j ∧ ∃ dir, idx = auxOffset + diameterIncreasingIndex n i j k hij dir) := by
  unfold encodeCriticality at hv
  simp only [List.flatMap_append, List.mem_append] at hv
  rcases hv with hv_di | hv_crit
  · -- Case: aux var from diVarClauses (encodeDiameterIncreasingForEdge)
    simp only [List.mem_flatMap, List.mem_map] at hv_di
    obtain ⟨clause, ⟨⟨i, j⟩, hpair_in, hclause_in2⟩, lit, hlit_in, heq⟩ := hv_di
    split_ifs at hclause_in2 with hij
    · -- Case: i < j, so clause comes from encodeDiameterIncreasingForEdge
      unfold encodeDiameterIncreasingForEdge at hclause_in2
      simp only [List.mem_flatMap, List.mem_append] at hclause_in2
      obtain ⟨k, hk_other, hclause_in3⟩ := hclause_in2
      simp only [otherVertices, List.mem_filter, List.mem_finRange, true_and,
                 Bool.and_eq_true, decide_eq_true_eq] at hk_other
      obtain ⟨hki, hkj⟩ := hk_other
      unfold encodeDiameterIncreasingVar at hclause_in3
      simp only [hki, hkj, ↓reduceIte] at hclause_in3
      rcases hclause_in3 with hclause_true | hclause_false
      · -- Case: isFirstDir = true
        simp only [decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true,
                   decide_eq_true_eq, List.cons_append, List.nil_append, List.mem_cons,
                   List.mem_filterMap, List.mem_finRange, Option.ite_none_left_eq_some, not_or,
                   Option.dite_none_right_eq_some, Option.some.injEq, true_and] at hclause_true
        rcases hclause_true with hc1 | hc2 | ⟨l, hl_in, hclause_eq⟩
        · -- c1 = [pos edgeV1K, neg diVar]
          subst hc1
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hlit_in
          rcases hlit_in with hlit_edge | hlit_di
          · -- edgeVar - not an aux var (edge or dummy .aux 0)
            subst hlit_edge; unfold edgeVar at heq
            split_ifs at heq with h1 h2
            · simp only [Literal.pos] at heq; cases heq  -- PropVar.edge ≠ PropVar.aux
            · simp only [Literal.pos] at heq; cases heq  -- PropVar.edge ≠ PropVar.aux
            · -- Dummy case: i = k (contradiction with hki)
              exfalso; exact hki (Fin.ext (Nat.le_antisymm (Nat.not_lt.mp h1) (Nat.not_lt.mp h2)))
          · -- diVar
            subst hlit_di; simp only [Literal.neg, PropVar.aux.injEq] at heq
            right; right; exact ⟨i, j, k, hij, hki, hkj, true, heq.symm⟩
        · -- c2 = [neg edgeV2K, neg diVar]
          subst hc2
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hlit_in
          rcases hlit_in with hlit_edge | hlit_di
          · subst hlit_edge; unfold edgeVar at heq
            split_ifs at heq with h1 h2
            · simp only [Literal.neg] at heq; cases heq
            · simp only [Literal.neg] at heq; cases heq
            · exfalso; exact hkj (Fin.ext (Nat.le_antisymm (Nat.not_lt.mp h1) (Nat.not_lt.mp h2)))
          · subst hlit_di; simp only [Literal.neg, PropVar.aux.injEq] at heq
            right; right; exact ⟨i, j, k, hij, hki, hkj, true, heq.symm⟩
        · -- c3s from filterMap
          obtain ⟨hv2k, hclause_eq'⟩ := hclause_eq
          subst hclause_eq'
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hlit_in
          rcases hlit_in with hlit_cn | hlit_di
          · -- commonNeighborIndex
            subst hlit_cn; simp only [Literal.neg, PropVar.aux.injEq] at heq
            left
            obtain ⟨⟨hli, hlj⟩, hlk⟩ := hl_in
            by_cases hjk : j < k
            · simp only [hjk, ↓reduceIte] at heq
              exact ⟨j, k, l, hjk, hlj, hlk, heq.symm⟩
            · have hkj' : k < j := Nat.lt_of_le_of_ne (Nat.not_lt.mp hjk) (fun h => hkj (Fin.ext h))
              simp only [hjk, ↓reduceIte] at heq
              exact ⟨k, j, l, hkj', hlk, hlj, heq.symm⟩
          · -- diameterIncreasingIndex
            subst hlit_di; simp only [Literal.neg, PropVar.aux.injEq] at heq
            right; right; exact ⟨i, j, k, hij, hki, hkj, true, heq.symm⟩
      · -- Case: isFirstDir = false (symmetric)
        simp only [decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true,
                   decide_eq_true_eq, List.cons_append, List.nil_append, List.mem_cons,
                   List.mem_filterMap, List.mem_finRange, Option.ite_none_left_eq_some, not_or,
                   Option.dite_none_right_eq_some, Option.some.injEq, true_and] at hclause_false
        rcases hclause_false with hc1 | hc2 | ⟨l, hl_in, hclause_eq⟩
        · subst hc1
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hlit_in
          rcases hlit_in with hlit_edge | hlit_di
          · subst hlit_edge; unfold edgeVar at heq
            split_ifs at heq with h1 h2
            · simp only [Literal.pos] at heq; cases heq
            · simp only [Literal.pos] at heq; cases heq
            · exfalso; exact hkj (Fin.ext (Nat.le_antisymm (Nat.not_lt.mp h1) (Nat.not_lt.mp h2)))
          · subst hlit_di; simp only [Literal.neg, PropVar.aux.injEq] at heq
            right; right; exact ⟨i, j, k, hij, hki, hkj, false, heq.symm⟩
        · subst hc2
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hlit_in
          rcases hlit_in with hlit_edge | hlit_di
          · subst hlit_edge; unfold edgeVar at heq
            split_ifs at heq with h1 h2
            · simp only [Literal.neg] at heq; cases heq
            · simp only [Literal.neg] at heq; cases heq
            · exfalso; exact hki (Fin.ext (Nat.le_antisymm (Nat.not_lt.mp h1) (Nat.not_lt.mp h2)))
          · subst hlit_di; simp only [Literal.neg, PropVar.aux.injEq] at heq
            right; right; exact ⟨i, j, k, hij, hki, hkj, false, heq.symm⟩
        · obtain ⟨hv2k, hclause_eq'⟩ := hclause_eq
          subst hclause_eq'
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hlit_in
          rcases hlit_in with hlit_cn | hlit_di
          · subst hlit_cn; simp only [Literal.neg, PropVar.aux.injEq] at heq
            left
            obtain ⟨⟨hli, hlj⟩, hlk⟩ := hl_in
            by_cases hik : i < k
            · simp only [hik, ↓reduceIte] at heq
              exact ⟨i, k, l, hik, hli, hlk, heq.symm⟩
            · have hki' : k < i := Nat.lt_of_le_of_ne (Nat.not_lt.mp hik) (fun h => hki (Fin.ext h))
              simp only [hik, ↓reduceIte] at heq
              exact ⟨k, i, l, hki', hlk, hli, heq.symm⟩
          · subst hlit_di; simp only [Literal.neg, PropVar.aux.injEq] at heq
            right; right; exact ⟨i, j, k, hij, hki, hkj, false, heq.symm⟩
    · -- Case: not (i < j), so clause list is empty
      simp only [List.not_mem_nil] at hclause_in2
  · -- Case: aux var from critClauses (encodeCriticalityClause)
    simp only [List.mem_flatMap, List.mem_map] at hv_crit
    obtain ⟨clause, ⟨hclause_in, lit, hlit_in, heq⟩⟩ := hv_crit
    simp only [List.mem_filterMap] at hclause_in
    obtain ⟨⟨i, j⟩, hpair_in, hclause_eq⟩ := hclause_in
    split_ifs at hclause_eq with hij
    · -- Case: i < j
      simp only [Option.some.injEq] at hclause_eq
      rw [← hclause_eq] at hlit_in
      unfold encodeCriticalityClause at hlit_in
      simp only [List.cons_append, List.nil_append, List.mem_cons,
                 List.mem_flatMap] at hlit_in
      rcases hlit_in with hlit_edge | hlit_ncn | ⟨k, hk_in, hlit_di⟩
      · -- Case: lit = neg edgeIJ (edge var, not aux)
        subst hlit_edge
        simp only [Literal.neg] at heq
        cases heq  -- PropVar.edge ≠ PropVar.aux
      · -- Case: lit = pos ncnVar (noCommonNeighborIndex)
        subst hlit_ncn
        simp only [Literal.pos, PropVar.aux.injEq] at heq
        right; left
        exact ⟨hn, i, j, hij, heq.symm⟩
      · -- Case: lit ∈ diLits (diameterIncreasingIndex)
        simp only [otherVertices, List.mem_filter, List.mem_finRange, true_and,
                   Bool.and_eq_true, decide_eq_true_eq] at hk_in
        obtain ⟨hki, hkj⟩ := hk_in
        simp only [List.mem_nil_iff, or_false] at hlit_di
        rcases hlit_di with hlit_di1 | hlit_di2
        · -- diameterIncreasingIndex with dir = true
          subst hlit_di1
          simp only [Literal.pos, PropVar.aux.injEq] at heq
          right; right
          exact ⟨i, j, k, hij, hki, hkj, true, heq.symm⟩
        · -- diameterIncreasingIndex with dir = false
          subst hlit_di2
          simp only [Literal.pos, PropVar.aux.injEq] at heq
          right; right
          exact ⟨i, j, k, hij, hki, hkj, false, heq.symm⟩

/-- Aux vars in D2C encoding are in range [auxOffset, auxOffset + murtySimonAuxCount).
    Note: The n > 2 hypothesis is required because D2C graphs require n ≥ 3 by definition,
    and the bounds proofs for noCommonNeighborIndex require n > 2. -/
lemma encodeDiameter2Critical_aux_range {n : Nat} (hn : n > 2) (auxOffset : Nat)
    (v : PropVar n)
    (hv : v ∈ (encodeDiameter2Critical n auxOffset).flatMap fun c => c.map Prod.fst) :
    match v with
    | .edge _ _ _ => True
    | .aux idx => auxOffset ≤ idx ∧ idx < auxOffset + murtySimonAuxCount n := by
  match v with
  | .edge _ _ _ => trivial
  | .aux idx =>
    have hcn_bound : ∀ i j k (hij : i < j) (hki : k ≠ i) (hkj : k ≠ j),
        auxOffset + commonNeighborIndex n i j k hij < auxOffset + murtySimonAuxCount n := by
      intro i j k hij hki hkj
      have hlt := commonNeighborIndex_lt_tripleCount' i j k hij hki hkj
      have hmono := tripleCount_le_murtySimonAuxCount' n
      omega
    have hncn_bound : ∀ i j (hij : i < j) (hn : n > 2),
        auxOffset + noCommonNeighborIndex n i j hij < auxOffset + murtySimonAuxCount n := by
      intro i j hij hn
      have hlt := noCommonNeighborIndex_lt_diameterIncreasingStart' i j hij
      have hmono := diameterIncreasingStart_le_murtySimonAuxCount' n hn
      omega
    have hdi_bound : ∀ i j k (hij : i < j) (hki : k ≠ i) (hkj : k ≠ j) dir,
        auxOffset + diameterIncreasingIndex n i j k hij dir < auxOffset + murtySimonAuxCount n := by
      intro i j k hij hki hkj dir
      have hn : n > 2 := by
        have hi : i.val < n := i.isLt
        have hj : j.val < n := j.isLt
        have hk : k.val < n := k.isLt
        have hij' : i.val < j.val := hij
        have hki' : k.val ≠ i.val := fun h => hki (Fin.ext h)
        have hkj' : k.val ≠ j.val := fun h => hkj (Fin.ext h)
        omega
      have hlt := diameterIncreasingIndex_lt_nonBipartiteWitnessStart' i j k hij hki hkj dir
      have hmono := nonBipartiteWitnessStart_le_murtySimonAuxCount' n hn
      omega
    unfold encodeDiameter2Critical at hv
    simp only [List.flatMap_append, List.mem_append] at hv
    apply hv.elim
    · -- Left case: (cn ∨ ncn) ∨ d2
      intro hv_left
      apply hv_left.elim
      · -- Left-Left case: cn ∨ ncn
        intro hv_left2
        apply hv_left2.elim
        · -- Case 1: from encodeAllCommonNeighbors
          intro hv_cn
          have hform := encodeAllCommonNeighbors_aux_form auxOffset idx hv_cn
          obtain ⟨i, j, k, hij, hki, hkj, hidx⟩ := hform
          constructor
          · rw [hidx]; exact Nat.le_add_right auxOffset _
          · rw [hidx]; exact hcn_bound i j k hij hki hkj
        · -- Case 2: from encodeAllNoCommonNeighbors
          intro hv_ncn
          have hform := encodeAllNoCommonNeighbors_aux_form auxOffset idx hv_ncn
          apply hform.elim
          · intro ⟨i, j, k, hij, hki, hkj, hidx⟩
            constructor
            · rw [hidx]; exact Nat.le_add_right auxOffset _
            · rw [hidx]; exact hcn_bound i j k hij hki hkj
          · intro ⟨hn, i, j, hij, hidx⟩
            constructor
            · rw [hidx]; exact Nat.le_add_right auxOffset _
            · rw [hidx]; exact hncn_bound i j hij hn
      · -- Case 3: from encodeDiameter2
        intro hv_d2
        have hform := encodeDiameter2_aux_form auxOffset idx hv_d2
        obtain ⟨i, j, k, hij, hki, hkj, hidx⟩ := hform
        constructor
        · rw [hidx]; exact Nat.le_add_right auxOffset _
        · rw [hidx]; exact hcn_bound i j k hij hki hkj
    · -- Case 4: from encodeCriticality
      intro hv_crit
      have hform := encodeCriticality_aux_form hn auxOffset idx hv_crit
      apply hform.elim
      · -- commonNeighborIndex case
        intro ⟨i, j, k, hij, hki, hkj, hidx⟩
        constructor
        · rw [hidx]; exact Nat.le_add_right auxOffset _
        · rw [hidx]; exact hcn_bound i j k hij hki hkj
      · -- nested Or: ncn ∨ di
        intro hform2
        apply hform2.elim
        · -- noCommonNeighborIndex case
          intro ⟨hn, i, j, hij, hidx⟩
          constructor
          · rw [hidx]; exact Nat.le_add_right auxOffset _
          · rw [hidx]; exact hncn_bound i j hij hn
        · -- diameterIncreasingIndex case
          intro ⟨i, j, k, hij, hki, hkj, dir, hidx⟩
          constructor
          · rw [hidx]; exact Nat.le_add_right auxOffset _
          · rw [hidx]; exact hdi_bound i j k hij hki hkj dir

/-- Aux vars in NonBipartite encoding are in range [auxOffset, auxOffset + murtySimonAuxCount) -/
lemma encodeNonBipartite_aux_range {n : Nat} (auxOffset : Nat)
    (v : PropVar n)
    (hv : v ∈ (encodeNonBipartite n auxOffset).flatMap fun c => c.map Prod.fst) :
    match v with
    | .edge _ _ _ => True
    | .aux idx => auxOffset ≤ idx ∧ idx < auxOffset + murtySimonAuxCount n := by
  match v with
  | .edge _ _ _ => trivial
  | .aux idx =>
    unfold encodeNonBipartite at hv
    simp only [List.flatMap_append, List.mem_append] at hv
    rcases hv with (hv_second | hv_first) | hv_clause

    · unfold encodeNonBipartiteWitnesses at hv_second
      simp only [List.mem_flatMap, List.mem_map, Prod.exists] at hv_second
      obtain ⟨c, ⟨⟨u', v'⟩, h_pair_mem, hc_eq'⟩, lit, hlit_mem, hv_eq⟩ := hv_second
      split_ifs at hc_eq' with huv hu0
      · -- Valid pair: 0 < u < v
        unfold encodeNonBipartiteWitnessVar at hc_eq'
        obtain ⟨_, hc_mem⟩ := hc_eq'
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc_mem
        rcases hc_mem with hc1 | hc2 | hc3 | hc4
        all_goals (
          first | subst hc1 | subst hc2 | subst hc3 | subst hc4
          obtain ⟨hlit_in_c, hlit_eq⟩ := hv_eq
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hlit_in_c
        )
        · -- Position 1: neg witnessVar
          subst hlit_eq
          rcases hlit_in_c with h1 | h2 | h3 | h4
          · -- First literal: neg witnessVar (aux)
            simp only [Literal.neg, Prod.mk.injEq] at h1
            obtain ⟨h1_var, _⟩ := h1
            simp only [PropVar.aux.injEq] at h1_var
            subst h1_var
            constructor
            · exact Nat.le_add_right auxOffset _
            · have hn : n > 2 := by have := (⟨u', v'⟩ : Fin n).isLt; have := h_pair_mem.isLt; omega
              exact Nat.add_lt_add_left (nonBipartiteWitnessIndex_lt_murtySimonAuxCount' hn ⟨u', v'⟩ h_pair_mem huv hu0) auxOffset
        · -- Position 2 (clause 2): [neg witnessVar, neg edge0U] - 2 literals
          subst hlit_eq
          rcases hlit_in_c with h1 | h2
          · -- First literal: neg witnessVar (aux)
            simp only [Literal.neg, Prod.mk.injEq] at h1
            obtain ⟨h1_var, _⟩ := h1
            simp only [PropVar.aux.injEq] at h1_var
            subst h1_var
            constructor
            · exact Nat.le_add_right auxOffset _
            · have hn : n > 2 := by have := (⟨u', v'⟩ : Fin n).isLt; have := h_pair_mem.isLt; omega
              exact Nat.add_lt_add_left (nonBipartiteWitnessIndex_lt_murtySimonAuxCount' hn ⟨u', v'⟩ h_pair_mem huv hu0) auxOffset
          · -- Second literal: neg edge0U (edge or aux 0)
            simp only [Literal.neg, Prod.mk.injEq] at h2
            obtain ⟨h2_var, _⟩ := h2
            simp only [Fin.lt_def] at h2_var
            split_ifs at h2_var with h0u_lt
        · -- Position 3 (clause 3): [neg witnessVar, neg edge0V] - 2 literals
          subst hlit_eq
          rcases hlit_in_c with h1 | h2
          · -- First literal: neg witnessVar (aux)
            simp only [Literal.neg, Prod.mk.injEq] at h1
            obtain ⟨h1_var, _⟩ := h1
            simp only [PropVar.aux.injEq] at h1_var
            subst h1_var
            constructor
            · exact Nat.le_add_right auxOffset _
            · have hn : n > 2 := by have := (⟨u', v'⟩ : Fin n).isLt; have := h_pair_mem.isLt; omega
              exact Nat.add_lt_add_left (nonBipartiteWitnessIndex_lt_murtySimonAuxCount' hn ⟨u', v'⟩ h_pair_mem huv hu0) auxOffset
          · -- Second literal: neg edge0V (edge or aux 0)
            simp only [Literal.neg, Prod.mk.injEq] at h2
            obtain ⟨h2_var, _⟩ := h2
            simp only [Fin.lt_def] at h2_var
            split_ifs at h2_var with h0v_lt
            have : 0 < h_pair_mem.val := Nat.lt_trans hu0 huv
            omega
        · -- Position 4 (clause 4): [neg edgeUV, pos edge0U, pos edge0V, pos witnessVar] - 4 literals
          subst hlit_eq
          rcases hlit_in_c with h1 | h2 | h3 | h4
          · -- First literal: neg edgeUV (edge, contradicts aux)
            simp only [Literal.neg, Prod.mk.injEq] at h1
            obtain ⟨h1_var, _⟩ := h1
            cases h1_var  -- PropVar.edge ≠ PropVar.aux
          · -- Second literal: pos edge0U (edge or aux 0)
            simp only [Literal.pos, Prod.mk.injEq] at h2
            obtain ⟨h2_var, _⟩ := h2
            split_ifs at h2_var with h0u_lt
            simp only [Fin.lt_def] at h0u_lt
            exact absurd hu0 h0u_lt
          · -- Third literal: pos edge0V (edge or aux 0)
            simp only [Literal.pos, Prod.mk.injEq] at h3
            obtain ⟨h3_var, _⟩ := h3
            split_ifs at h3_var with h0v_lt
            simp only [Fin.lt_def] at h0v_lt
            have : 0 < h_pair_mem.val := Nat.lt_trans hu0 huv
            omega
          · -- Fourth literal: pos witnessVar (aux)
            simp only [Literal.pos, Prod.mk.injEq] at h4
            obtain ⟨h4_var, _⟩ := h4
            simp only [PropVar.aux.injEq] at h4_var
            subst h4_var
            constructor
            · exact Nat.le_add_right auxOffset _
            · have hn : n > 2 := by have := (⟨u', v'⟩ : Fin n).isLt; have := h_pair_mem.isLt; omega
              exact Nat.add_lt_add_left (nonBipartiteWitnessIndex_lt_murtySimonAuxCount' hn ⟨u', v'⟩ h_pair_mem huv hu0) auxOffset
      · -- hu0 = false, so no clauses generated
        simp only [List.mem_nil_iff] at hc_eq'
        obtain ⟨h1, h2⟩ := hc_eq'
        exact False.elim h2
      · -- huv = false, so no clauses generated
        simp only [List.mem_nil_iff] at hc_eq'
        exact False.elim hc_eq'.2

    · unfold encodeFirstNeighborhoodWitnesses at hv_first
      simp only [List.mem_flatMap, List.mem_map, Prod.exists] at hv_first
      obtain ⟨c, ⟨⟨x', y'⟩, h_pair_mem, hc_eq'⟩, lit, hlit_mem, hv_eq⟩ := hv_first
      split_ifs at hc_eq' with hxy hx0
      · -- Valid pair: 0 < x < y
        unfold encodeFirstNeighborhoodWitnessVar at hc_eq'
        obtain ⟨_, hc_mem⟩ := hc_eq'
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc_mem
        rcases hc_mem with hc1 | hc2 | hc3 | hc4
        all_goals (
          first | subst hc1 | subst hc2 | subst hc3 | subst hc4
          obtain ⟨hlit_in_c, hlit_eq⟩ := hv_eq
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hlit_in_c
        )
        · -- Position 1 (clause 1): [neg witnessVar, pos edgeXY] - 2 literals
          subst hlit_eq
          rcases hlit_in_c with h1 | h2
          · -- First literal: neg witnessVar (aux)
            simp only [Literal.neg, Prod.mk.injEq] at h1
            obtain ⟨h1_var, _⟩ := h1
            simp only [PropVar.aux.injEq] at h1_var
            subst h1_var
            constructor
            · exact Nat.le_add_right auxOffset _
            · have hn : n > 2 := by have := (⟨x', y'⟩ : Fin n).isLt; have := h_pair_mem.isLt; omega
              exact Nat.add_lt_add_left (firstNeighborhoodWitnessIndex_lt_murtySimonAuxCount' hn ⟨x', y'⟩ h_pair_mem hxy hx0) auxOffset
          · -- Second literal: pos edgeXY (edge, contradicts aux)
            simp only [Literal.pos, Prod.mk.injEq] at h2
            obtain ⟨h2_var, _⟩ := h2
            cases h2_var  -- PropVar.edge ≠ PropVar.aux
        · -- Position 2 (clause 2): [neg witnessVar, pos edge0X] - 2 literals
          subst hlit_eq
          rcases hlit_in_c with h1 | h2
          · -- First literal: neg witnessVar (aux)
            simp only [Literal.neg, Prod.mk.injEq] at h1
            obtain ⟨h1_var, _⟩ := h1
            simp only [PropVar.aux.injEq] at h1_var
            subst h1_var
            constructor
            · exact Nat.le_add_right auxOffset _
            · have hn : n > 2 := by have := (⟨x', y'⟩ : Fin n).isLt; have := h_pair_mem.isLt; omega
              exact Nat.add_lt_add_left (firstNeighborhoodWitnessIndex_lt_murtySimonAuxCount' hn ⟨x', y'⟩ h_pair_mem hxy hx0) auxOffset
          · -- Second literal: pos edge0X (edge or aux 0)
            simp only [Literal.pos, Prod.mk.injEq] at h2
            obtain ⟨h2_var, _⟩ := h2
            simp only [Fin.lt_def] at h2_var
            split_ifs at h2_var with h0x_lt
        · -- Position 3 (clause 3): [neg witnessVar, pos edge0Y] - 2 literals
          subst hlit_eq
          rcases hlit_in_c with h1 | h2
          · -- First literal: neg witnessVar (aux)
            simp only [Literal.neg, Prod.mk.injEq] at h1
            obtain ⟨h1_var, _⟩ := h1
            simp only [PropVar.aux.injEq] at h1_var
            subst h1_var
            constructor
            · exact Nat.le_add_right auxOffset _
            · have hn : n > 2 := by have := (⟨x', y'⟩ : Fin n).isLt; have := h_pair_mem.isLt; omega
              exact Nat.add_lt_add_left (firstNeighborhoodWitnessIndex_lt_murtySimonAuxCount' hn ⟨x', y'⟩ h_pair_mem hxy hx0) auxOffset
          · -- Second literal: pos edge0Y (edge or aux 0)
            simp only [Literal.pos, Prod.mk.injEq] at h2
            obtain ⟨h2_var, _⟩ := h2
            simp only [Fin.lt_def] at h2_var
            split_ifs at h2_var with h0y_lt
            have : 0 < h_pair_mem.val := Nat.lt_trans hx0 hxy
            omega
        · -- Position 4 (clause 4): [neg edge0X, neg edge0Y, neg edgeXY, pos witnessVar] - 4 literals
          subst hlit_eq
          rcases hlit_in_c with h1 | h2 | h3 | h4
          · -- First literal: neg edge0X (edge or aux 0)
            simp only [Literal.neg, Prod.mk.injEq] at h1
            obtain ⟨h1_var, _⟩ := h1
            split_ifs at h1_var with h0x_lt
            simp only [Fin.lt_def] at h0x_lt
            exact absurd hx0 h0x_lt
          · -- Second literal: neg edge0Y (edge or aux 0)
            simp only [Literal.neg, Prod.mk.injEq] at h2
            obtain ⟨h2_var, _⟩ := h2
            split_ifs at h2_var with h0y_lt
            simp only [Fin.lt_def] at h0y_lt
            have : 0 < h_pair_mem.val := Nat.lt_trans hx0 hxy
            omega
          · -- Third literal: neg edgeXY (edge, contradicts aux)
            simp only [Literal.neg, Prod.mk.injEq] at h3
            obtain ⟨h3_var, _⟩ := h3
            cases h3_var  -- PropVar.edge ≠ PropVar.aux
          · -- Fourth literal: pos witnessVar (aux)
            simp only [Literal.pos, Prod.mk.injEq] at h4
            obtain ⟨h4_var, _⟩ := h4
            simp only [PropVar.aux.injEq] at h4_var
            subst h4_var
            constructor
            · exact Nat.le_add_right auxOffset _
            · have hn : n > 2 := by have := (⟨x', y'⟩ : Fin n).isLt; have := h_pair_mem.isLt; omega
              exact Nat.add_lt_add_left (firstNeighborhoodWitnessIndex_lt_murtySimonAuxCount' hn ⟨x', y'⟩ h_pair_mem hxy hx0) auxOffset
      · -- hx0 = false, so no clauses generated
        simp only [List.mem_nil_iff] at hc_eq'
        obtain ⟨h1, h2⟩ := hc_eq'
        exact False.elim h2
      · -- hxy = false, so no clauses generated
        simp only [List.mem_nil_iff] at hc_eq'
        exact False.elim hc_eq'.2

    · unfold encodeNonBipartiteClause at hv_clause
      simp only at hv_clause
      split_ifs at hv_clause with h_empty
      · simp only [List.flatMap_nil, List.not_mem_nil] at hv_clause
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
                   List.mem_map] at hv_clause
        obtain ⟨lit, hlit_mem, hv_eq⟩ := hv_clause
        simp only [List.mem_append] at hlit_mem
        rcases hlit_mem with hlit_second | hlit_first
        · -- Literal from second neighborhood (nonBipartiteWitness)
          simp only [List.mem_filterMap, Prod.exists] at hlit_second
          obtain ⟨u, v_fin, h_pair_mem, h_lit_eq⟩ := hlit_second
          split_ifs at h_lit_eq with huv hu0
          · -- Valid pair
            simp only [Option.some.injEq] at h_lit_eq
            subst h_lit_eq
            simp only [Literal.pos] at hv_eq
            simp only [PropVar.aux.injEq] at hv_eq
            subst hv_eq
            constructor
            · exact Nat.le_add_right auxOffset _
            · have hn : n > 2 := by have := u.isLt; have := v_fin.isLt; omega
              exact Nat.add_lt_add_left (nonBipartiteWitnessIndex_lt_murtySimonAuxCount' hn u v_fin huv hu0) auxOffset
        · -- Literal from first neighborhood (firstNeighborhoodWitness)
          simp only [List.mem_filterMap, Prod.exists] at hlit_first
          obtain ⟨x, y_fin, h_pair_mem, h_lit_eq⟩ := hlit_first
          split_ifs at h_lit_eq with hxy hx0
          · -- Valid pair
            simp only [Option.some.injEq] at h_lit_eq
            subst h_lit_eq
            simp only [Literal.pos] at hv_eq
            simp only [PropVar.aux.injEq] at hv_eq
            subst hv_eq
            constructor
            · exact Nat.le_add_right auxOffset _
            · have hn : n > 2 := by have := x.isLt; have := y_fin.isLt; omega
              exact Nat.add_lt_add_left (firstNeighborhoodWitnessIndex_lt_murtySimonAuxCount' hn x y_fin hxy hx0) auxOffset


/-- Aux vars in MinEdges encoding are in range [auxOffset, ...) -/
lemma encodeMinEdges_aux_range {n : Nat} (m auxOffset : Nat)
    (v : PropVar n)
    (hv : v ∈ ((encodeMinEdges n m auxOffset).1).flatMap fun c => c.map Prod.fst) :
    match v with
    | .edge _ _ _ => True
    | .aux idx => auxOffset ≤ idx := by
  match v with
  | .edge _ _ _ => trivial
  | .aux idx =>
    simp only [List.mem_flatMap, List.mem_map] at hv
    obtain ⟨c, hc_mem, lit, hlit_mem, hv_eq⟩ := hv
    unfold encodeMinEdges at hc_mem
    have hbounds := aux_in_encodeAtLeastK (allEdgeVars n) m auxOffset
      (allEdgeVars_all_edge n) c hc_mem lit hlit_mem idx
      (by simp only [Literal.var]; exact hv_eq)
    exact hbounds.1

/-- Semantic witness for D2C + NonBipartite encoding.
    Sets edge vars same as σ, sets aux vars to their semantic values by searching
    for the matching index in each category.

    Key insight for completeness:
    - Setting aux vars to their semantic values satisfies:
      1. The equivalence clauses (auxVar ↔ semantic condition)
      2. The existential clauses (via the semantic properties IsDiameter2, etc.)
-/
def semanticMSWitness (n : Nat) (σ : Assignment n) (auxOffset : Nat) : Assignment n := fun v =>
  match v with
  | .edge i j h => σ (.edge i j h)
  | .aux idx =>
    if idx < auxOffset then false
    else
      let cnResult := (List.finRange n).findSome? fun i =>
        (List.finRange n).findSome? fun j =>
          if hij : i < j then
            (List.finRange n).findSome? fun k =>
              if _hk : k ≠ i ∧ k ≠ j then
                if idx = auxOffset + commonNeighborIndex n i j k hij
                then some (commonNeighborSem σ i j k)
                else none
              else none
          else none
      match cnResult with
      | some b => b
      | none =>
        let ncnResult := (List.finRange n).findSome? fun i =>
          (List.finRange n).findSome? fun j =>
            if hij : i < j then
              if idx = auxOffset + noCommonNeighborIndex n i j hij
              then some (noCommonNeighborSem σ i j)
              else none
            else none
        match ncnResult with
        | some b => b
        | none =>
          let diResult := (List.finRange n).findSome? fun i =>
            (List.finRange n).findSome? fun j =>
              if hij : i < j then
                (List.finRange n).findSome? fun k =>
                  if k ≠ i ∧ k ≠ j then
                    if idx = auxOffset + diameterIncreasingIndex n i j k hij true
                    then some (diameterIncreasingSem σ i j k true)
                    else if idx = auxOffset + diameterIncreasingIndex n i j k hij false
                    then some (diameterIncreasingSem σ i j k false)
                    else none
                  else none
              else none
          match diResult with
          | some b => b
          | none =>
            let nbwResult := (List.finRange n).findSome? fun u =>
              (List.finRange n).findSome? fun v =>
                if huv : u < v then
                  if hu0 : 0 < u.val then
                    if idx = auxOffset + nonBipartiteWitnessIndex n u v huv hu0
                    then some (nonBipartiteWitnessSem σ u v hu0)
                    else none
                  else none
                else none
            match nbwResult with
            | some b => b
            | none =>
              let fnwResult := (List.finRange n).findSome? fun x =>
                (List.finRange n).findSome? fun y =>
                  if hxy : x < y then
                    if hx0 : 0 < x.val then
                      if idx = auxOffset + firstNeighborhoodWitnessIndex n x y hxy hx0
                      then some (firstNeighborhoodWitnessSem σ x y hx0)
                      else none
                    else none
                  else none
              match fnwResult with
              | some b => b
              | none => false

/-- The semantic witness agrees on edges -/
lemma semanticMSWitness_edge (n : Nat) (σ : Assignment n) (auxOffset : Nat)
    (i j : Fin n) (h : i < j) :
    semanticMSWitness n σ auxOffset (.edge i j h) = σ (.edge i j h) := rfl

/-- The semantic witness sets aux vars below auxOffset to false -/
lemma semanticMSWitness_aux_low (n : Nat) (σ : Assignment n) (auxOffset : Nat)
    (idx : Nat) (hidx : idx < auxOffset) :
    semanticMSWitness n σ auxOffset (.aux idx) = false := by
  simp only [semanticMSWitness, hidx, ↓reduceIte]

/-! ### Helper lemmas for findSome? searches -/

/-- If f x = some y for some x ∈ l, then l.findSome? f = some z for some z -/
lemma List.findSome?_exists_of_mem {α β : Type*} (l : List α) (f : α → Option β)
    (x : α) (y : β) (hx : x ∈ l) (hfx : f x = some y) :
    ∃ z, l.findSome? f = some z := by
  induction l with
  | nil => simp at hx
  | cons a as ih =>
    simp only [List.findSome?]
    cases hf : f a
    · cases hx with
      | head => rw [hfx] at hf; exact absurd hf (Option.noConfusion)
      | tail _ hx' => exact ih hx'
    · exact ⟨_, rfl⟩

/-- If f returns none for all elements, then findSome? returns none -/
lemma List.findSome?_all_none {α : Type u} {β : Type v} (l : List α) (f : α → Option β)
    (h : ∀ x ∈ l, f x = none) : l.findSome? f = none := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.findSome?]
    have ha : f a = none := h a (List.Mem.head as)
    rw [ha]
    apply ih
    intro x hx
    exact h x (List.Mem.tail a hx)

/-- If x is the unique element in l for which f returns some, findSome? returns that value -/
lemma List.findSome?_unique {α : Type u} {β : Type v} (l : List α) (f : α → Option β)
    (x : α) (y : β) (hx : x ∈ l) (hfx : f x = some y) (huniq : ∀ x' ∈ l, x' ≠ x → f x' = none) :
    l.findSome? f = some y := by
  induction l with
  | nil => simp at hx
  | cons a as ih =>
    simp only [List.findSome?]
    cases heq : f a with
    | none =>
      cases hx with
      | head => rw [hfx] at heq; exact absurd heq (Option.noConfusion)
      | tail _ hx' =>
        apply ih hx'
        intro x' hx'_mem hne
        exact huniq x' (List.Mem.tail a hx'_mem) hne
    | some b =>
      by_cases ha : a = x
      · subst ha
        simp only [hfx] at heq
        rw [heq]
      · have hfa_none : f a = none := huniq a (List.Mem.head as) ha
        rw [hfa_none] at heq
        exact absurd heq (Option.noConfusion)

/-- Helper: kIdx for commonNeighborIndex is always < n - 2 -/
lemma commonNeighborIndex_kIdx_lt {n : Nat} (i j k : Fin n) (hij : i < j) (hki : k ≠ i) (hkj : k ≠ j) :
    (if k.val < i.val then k.val else if k.val < j.val then k.val - 1 else k.val - 2) < n - 2 := by
  by_cases hki_lt : k.val < i.val
  · -- k < i: kIdx = k.val
    simp only [hki_lt, ↓reduceIte]
    have : i.val < n := i.isLt
    have : j.val < n := j.isLt
    omega
  · simp only [hki_lt, ↓reduceIte]
    by_cases hkj_lt : k.val < j.val
    · -- i ≤ k < j: kIdx = k.val - 1
      simp only [hkj_lt, ↓reduceIte]
      have : j.val < n := j.isLt
      have : k.val ≥ i.val := Nat.not_lt.mp hki_lt
      have hkne : k.val ≠ i.val := fun h => hki (Fin.ext h)
      omega
    · -- k ≥ j: kIdx = k.val - 2
      simp only [hkj_lt, ↓reduceIte]
      have : k.val < n := k.isLt
      have : k.val ≥ j.val := Nat.not_lt.mp hkj_lt
      have hkne_j : k.val ≠ j.val := fun h => hkj (Fin.ext h)
      omega

/-- Helper: the pairIdx ranges for consecutive i values are disjoint.
    max pairIdx for i = i*(2n-i-1)/2 + (n-i-2) < min pairIdx for i+1 = (i+1)*(2n-i-2)/2
    This is the key lemma ensuring the triangular encoding gives disjoint ranges. -/
lemma pairIdx_range_disjoint (n i : Nat) (hn : i + 2 ≤ n) :
    i * (2 * n - i - 1) / 2 + (n - i - 2) < (i + 1) * (2 * n - i - 2) / 2 := by
  have heven1 : 2 ∣ i * (2 * n - i - 1) := by
    rcases Nat.mod_two_eq_zero_or_one i with hi | hi
    · have hdvd : 2 ∣ i := Nat.dvd_of_mod_eq_zero hi
      exact Nat.dvd_trans hdvd (Nat.dvd_mul_right i _)
    · have h2n : (2 * n - i - 1) % 2 = 0 := by omega
      have hdvd : 2 ∣ (2 * n - i - 1) := Nat.dvd_of_mod_eq_zero h2n
      exact Nat.dvd_trans hdvd (Nat.dvd_mul_left (2 * n - i - 1) i)
  have heven2 : 2 ∣ (i + 1) * (2 * n - i - 2) := by
    rcases Nat.mod_two_eq_zero_or_one (i + 1) with hi | hi
    · have hdvd : 2 ∣ (i + 1) := Nat.dvd_of_mod_eq_zero hi
      exact Nat.dvd_trans hdvd (Nat.dvd_mul_right (i + 1) _)
    · have h2n : (2 * n - i - 2) % 2 = 0 := by omega
      have hdvd : 2 ∣ (2 * n - i - 2) := Nat.dvd_of_mod_eq_zero h2n
      exact Nat.dvd_trans hdvd (Nat.dvd_mul_left (2 * n - i - 2) (i + 1))
  have halg : i * (2 * n - i - 1) + 2 * (n - i - 2) + 2 = (i + 1) * (2 * n - i - 2) := by
    have h1 : 2 * n - i - 2 = 2 * (n - i - 2) + i + 2 := by omega
    have h2 : 2 * n - i - 1 = 2 * (n - i - 2) + i + 3 := by omega
    rw [h1, h2]
    have key : ∀ a : Nat, i * (2 * a + i + 3) + 2 * a + 2 = (i + 1) * (2 * a + i + 2) := by
      intro a
      have rhs_expand : (i + 1) * (2 * a + i + 2) = i * (2 * a + i + 2) + (2 * a + i + 2) := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [rhs_expand]
      have lhs_factor : i * (2 * a + i + 3) = i * (2 * a + i + 2) + i := by
        have h : 2 * a + i + 3 = (2 * a + i + 2) + 1 := by omega
        rw [h, Nat.mul_add, Nat.mul_one]
      rw [lhs_factor]
      omega
    exact key (n - i - 2)
  have hdiv1 : 2 * (i * (2 * n - i - 1) / 2) = i * (2 * n - i - 1) := Nat.mul_div_cancel' heven1
  have hdiv2 : 2 * ((i + 1) * (2 * n - i - 2) / 2) = (i + 1) * (2 * n - i - 2) := Nat.mul_div_cancel' heven2
  have hlt : i * (2 * n - i - 1) / 2 + (n - i - 2) + 1 = (i + 1) * (2 * n - i - 2) / 2 := by
    have heq : 2 * (i * (2 * n - i - 1) / 2 + (n - i - 2) + 1) = 2 * ((i + 1) * (2 * n - i - 2) / 2) := by
      calc 2 * (i * (2 * n - i - 1) / 2 + (n - i - 2) + 1)
          = 2 * (i * (2 * n - i - 1) / 2) + 2 * (n - i - 2) + 2 := by omega
        _ = i * (2 * n - i - 1) + 2 * (n - i - 2) + 2 := by rw [hdiv1]
        _ = (i + 1) * (2 * n - i - 2) := halg
        _ = 2 * ((i + 1) * (2 * n - i - 2) / 2) := by rw [hdiv2]
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) heq
  omega

/-- Helper: the pairIdx base value is monotonically increasing.
    For a ≤ b with b + 1 ≤ n, we have a*(2n-a-1)/2 ≤ b*(2n-b-1)/2 -/
lemma pairIdx_base_mono (n a b : Nat) (hab : a ≤ b) (hbn : b + 1 ≤ n) :
    a * (2 * n - a - 1) / 2 ≤ b * (2 * n - b - 1) / 2 := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
  subst hd
  clear hab
  induction d with
  | zero => simp
  | succ d' ih =>
    have hd'n : a + d' + 1 ≤ n := by omega
    have ih' := ih hd'n
    have h_step : (a + d') * (2 * n - (a + d') - 1) / 2 ≤ (a + d' + 1) * (2 * n - (a + d' + 1) - 1) / 2 := by
      have heq1 : 2 * n - (a + d' + 1) - 1 = 2 * n - a - d' - 2 := by omega
      have heq2 : 2 * n - (a + d') - 1 = 2 * n - a - d' - 1 := by omega
      rw [heq1, heq2]
      have heven1 : 2 ∣ (a + d') * (2 * n - a - d' - 1) := by
        rcases Nat.mod_two_eq_zero_or_one (a + d') with hx | hx
        · exact Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hx) (Nat.dvd_mul_right (a + d') _)
        · have h2n : (2 * n - a - d' - 1) % 2 = 0 := by omega
          exact Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h2n) (Nat.dvd_mul_left _ (a + d'))
      have heven2 : 2 ∣ (a + d' + 1) * (2 * n - a - d' - 2) := by
        rcases Nat.mod_two_eq_zero_or_one (a + d' + 1) with hx | hx
        · exact Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hx) (Nat.dvd_mul_right (a + d' + 1) _)
        · have h2n : (2 * n - a - d' - 2) % 2 = 0 := by omega
          exact Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h2n) (Nat.dvd_mul_left _ (a + d' + 1))
      have hdiv1 : 2 * ((a + d') * (2 * n - a - d' - 1) / 2) = (a + d') * (2 * n - a - d' - 1) := Nat.mul_div_cancel' heven1
      have hdiv2 : 2 * ((a + d' + 1) * (2 * n - a - d' - 2) / 2) = (a + d' + 1) * (2 * n - a - d' - 2) := Nat.mul_div_cancel' heven2
      have halg : (a + d' + 1) * (2 * n - a - d' - 2) = (a + d') * (2 * n - a - d' - 1) + 2 * (n - a - d' - 1) := by
        have h1 : 2 * n - a - d' - 2 = 2 * (n - a - d' - 2) + (a + d') + 2 := by omega
        have h2 : 2 * n - a - d' - 1 = 2 * (n - a - d' - 2) + (a + d') + 3 := by omega
        rw [h1, h2]
        have hc : n - a - d' - 1 = (n - a - d' - 2) + 1 := by omega
        rw [hc]
        have expand_lhs : (a + d' + 1) * (2 * (n - a - d' - 2) + (a + d') + 2) =
                          (a + d') * (2 * (n - a - d' - 2) + (a + d') + 2) + (2 * (n - a - d' - 2) + (a + d') + 2) := by
          rw [Nat.add_mul, Nat.one_mul]
        have expand_rhs : (a + d') * (2 * (n - a - d' - 2) + (a + d') + 3) =
                          (a + d') * (2 * (n - a - d' - 2) + (a + d') + 2) + (a + d') := by
          have h : 2 * (n - a - d' - 2) + (a + d') + 3 = (2 * (n - a - d' - 2) + (a + d') + 2) + 1 := by omega
          rw [h, Nat.mul_add, Nat.mul_one]
        rw [expand_lhs, expand_rhs]
        have hM : 2 * (n - a - d' - 2) + (a + d') + 2 = (a + d') + 2 * ((n - a - d' - 2) + 1) := by omega
        omega
      have h_eq : (a + d' + 1) * (2 * n - a - d' - 2) / 2 = (a + d') * (2 * n - a - d' - 1) / 2 + (n - a - d' - 1) := by
        have heq : 2 * ((a + d' + 1) * (2 * n - a - d' - 2) / 2) = 2 * ((a + d') * (2 * n - a - d' - 1) / 2 + (n - a - d' - 1)) := by
          rw [hdiv2, Nat.mul_add, hdiv1, halg]
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) heq
      rw [h_eq]
      exact Nat.le_add_right _ _
    exact Nat.le_trans ih' h_step

/-- Helper: pairIdx encoding is injective.
    The pair index formula i*(2n-i-1)/2 + (j-i-1) is the standard triangular encoding.
    For each i, the possible j values (i+1 to n-1) give consecutive indices.
    Different i values give disjoint ranges, so equal pairIdx implies equal (i, j). -/
lemma pairIdx_injective {n : Nat} {i j i' j' : Fin n} (hij : i < j) (hij' : i' < j')
    (heq : i.val * (2 * n - i.val - 1) / 2 + (j.val - i.val - 1) =
           i'.val * (2 * n - i'.val - 1) / 2 + (j'.val - i'.val - 1)) :
    i = i' ∧ j = j' := by
  have hi_eq_or : i.val = i'.val ∨ i.val < i'.val ∨ i'.val < i.val := by omega
  rcases hi_eq_or with heq_i | hlt | hgt
  · -- Case i.val = i'.val, so i = i'
    have hi_eq : i = i' := Fin.ext heq_i
    constructor
    · exact hi_eq
    · -- Show j = j' from the equation
      subst hi_eq
      have hcancel : j.val - i.val - 1 = j'.val - i.val - 1 := Nat.add_left_cancel heq
      have hj_pos : j.val > i.val := hij
      have hj'_pos : j'.val > i.val := hij'
      have hj_eq_val : j.val = j'.val := by omega
      exact Fin.ext hj_eq_val
  · -- Case i < i': derive contradiction
    exfalso
    have h_lhs_bound : i.val * (2 * n - i.val - 1) / 2 + (j.val - i.val - 1) ≤
                       i.val * (2 * n - i.val - 1) / 2 + (n - i.val - 2) := by
      apply Nat.add_le_add_left
      have hj_lt : j.val < n := j.isLt
      omega
    have h_rhs_bound : i'.val * (2 * n - i'.val - 1) / 2 ≤
                       i'.val * (2 * n - i'.val - 1) / 2 + (j'.val - i'.val - 1) := by
      omega
    have hn_bound : i.val + 2 ≤ n := by
      have hj_lt : j.val < n := j.isLt
      omega
    have h_gap := pairIdx_range_disjoint n i.val hn_bound
    have h_min_mono : (i.val + 1) * (2 * n - i.val - 2) / 2 ≤ i'.val * (2 * n - i'.val - 1) / 2 := by
      have hab : i.val + 1 ≤ i'.val := hlt
      have hbn : i'.val + 1 ≤ n := by have := j'.isLt; omega
      exact pairIdx_base_mono n (i.val + 1) i'.val hab hbn
    have h_lt : i.val * (2 * n - i.val - 1) / 2 + (j.val - i.val - 1) <
                i'.val * (2 * n - i'.val - 1) / 2 + (j'.val - i'.val - 1) := by
      calc i.val * (2 * n - i.val - 1) / 2 + (j.val - i.val - 1)
          ≤ i.val * (2 * n - i.val - 1) / 2 + (n - i.val - 2) := h_lhs_bound
        _ < (i.val + 1) * (2 * n - i.val - 2) / 2 := h_gap
        _ ≤ i'.val * (2 * n - i'.val - 1) / 2 := h_min_mono
        _ ≤ i'.val * (2 * n - i'.val - 1) / 2 + (j'.val - i'.val - 1) := h_rhs_bound
    exact Nat.lt_irrefl _ (heq ▸ h_lt)
  · -- Case i' < i: symmetric
    exfalso
    have h_lhs_bound : i'.val * (2 * n - i'.val - 1) / 2 + (j'.val - i'.val - 1) ≤
                       i'.val * (2 * n - i'.val - 1) / 2 + (n - i'.val - 2) := by
      apply Nat.add_le_add_left
      have hj'_lt : j'.val < n := j'.isLt
      omega
    have h_rhs_bound : i.val * (2 * n - i.val - 1) / 2 ≤
                       i.val * (2 * n - i.val - 1) / 2 + (j.val - i.val - 1) := by
      omega
    have hn_bound : i'.val + 2 ≤ n := by
      have hj'_lt : j'.val < n := j'.isLt
      omega
    have h_gap := pairIdx_range_disjoint n i'.val hn_bound
    have h_min_mono : (i'.val + 1) * (2 * n - i'.val - 2) / 2 ≤ i.val * (2 * n - i.val - 1) / 2 := by
      have hab : i'.val + 1 ≤ i.val := hgt
      have hbn : i.val + 1 ≤ n := by have := j.isLt; omega
      exact pairIdx_base_mono n (i'.val + 1) i.val hab hbn
    have h_lt : i'.val * (2 * n - i'.val - 1) / 2 + (j'.val - i'.val - 1) <
                i.val * (2 * n - i.val - 1) / 2 + (j.val - i.val - 1) := by
      calc i'.val * (2 * n - i'.val - 1) / 2 + (j'.val - i'.val - 1)
          ≤ i'.val * (2 * n - i'.val - 1) / 2 + (n - i'.val - 2) := h_lhs_bound
        _ < (i'.val + 1) * (2 * n - i'.val - 2) / 2 := h_gap
        _ ≤ i.val * (2 * n - i.val - 1) / 2 := h_min_mono
        _ ≤ i.val * (2 * n - i.val - 1) / 2 + (j.val - i.val - 1) := h_rhs_bound
    exact Nat.lt_irrefl _ (heq.symm ▸ h_lt)

/-- Injectivity of commonNeighborIndex: if two triples produce the same index, they are equal.
    This is crucial for showing the semantic witness search returns the correct value. -/
lemma commonNeighborIndex_injective {n : Nat} {i j k i' j' k' : Fin n}
    {hij : i < j} {hij' : i' < j'} (hki : k ≠ i) (hkj : k ≠ j) (hki' : k' ≠ i') (hkj' : k' ≠ j')
    (heq : commonNeighborIndex n i j k hij = commonNeighborIndex n i' j' k' hij') :
    i = i' ∧ j = j' ∧ k = k' := by
  unfold commonNeighborIndex at heq

  set pairIdx := i.val * (2 * n - i.val - 1) / 2 + (j.val - i.val - 1) with hpairIdx
  set pairIdx' := i'.val * (2 * n - i'.val - 1) / 2 + (j'.val - i'.val - 1) with hpairIdx'
  set kIdx := if k.val < i.val then k.val else if k.val < j.val then k.val - 1 else k.val - 2 with hkIdx
  set kIdx' := if k'.val < i'.val then k'.val else if k'.val < j'.val then k'.val - 1 else k'.val - 2 with hkIdx'

  have hkIdx_lt : kIdx < n - 2 := commonNeighborIndex_kIdx_lt i j k hij hki hkj
  have hkIdx'_lt : kIdx' < n - 2 := commonNeighborIndex_kIdx_lt i' j' k' hij' hki' hkj'


  have hn2_pos : n - 2 > 0 := by
    have : i.val < n := i.isLt
    have : j.val < n := j.isLt
    have : i.val < j.val := hij
    omega

  have heq_idx : pairIdx * (n - 2) + kIdx = pairIdx' * (n - 2) + kIdx' := heq

  have hdiv1 : (pairIdx * (n - 2) + kIdx) / (n - 2) = pairIdx := by
    have h1 : kIdx / (n - 2) = 0 := Nat.div_eq_of_lt hkIdx_lt
    calc (pairIdx * (n - 2) + kIdx) / (n - 2)
        = (kIdx + pairIdx * (n - 2)) / (n - 2) := by rw [Nat.add_comm]
      _ = kIdx / (n - 2) + pairIdx := Nat.add_mul_div_right kIdx pairIdx hn2_pos
      _ = 0 + pairIdx := by rw [h1]
      _ = pairIdx := Nat.zero_add _

  have hdiv2 : (pairIdx' * (n - 2) + kIdx') / (n - 2) = pairIdx' := by
    have h1 : kIdx' / (n - 2) = 0 := Nat.div_eq_of_lt hkIdx'_lt
    calc (pairIdx' * (n - 2) + kIdx') / (n - 2)
        = (kIdx' + pairIdx' * (n - 2)) / (n - 2) := by rw [Nat.add_comm]
      _ = kIdx' / (n - 2) + pairIdx' := Nat.add_mul_div_right kIdx' pairIdx' hn2_pos
      _ = 0 + pairIdx' := by rw [h1]
      _ = pairIdx' := Nat.zero_add _

  have hpair_eq : pairIdx = pairIdx' := by
    calc pairIdx
        = (pairIdx * (n - 2) + kIdx) / (n - 2) := hdiv1.symm
      _ = (pairIdx' * (n - 2) + kIdx') / (n - 2) := by rw [heq_idx]
      _ = pairIdx' := hdiv2

  have hmod1 : (pairIdx * (n - 2) + kIdx) % (n - 2) = kIdx := by
    calc (pairIdx * (n - 2) + kIdx) % (n - 2)
        = (kIdx + pairIdx * (n - 2)) % (n - 2) := by rw [Nat.add_comm]
      _ = kIdx % (n - 2) := Nat.add_mul_mod_self_right kIdx pairIdx (n - 2)
      _ = kIdx := Nat.mod_eq_of_lt hkIdx_lt

  have hmod2 : (pairIdx' * (n - 2) + kIdx') % (n - 2) = kIdx' := by
    calc (pairIdx' * (n - 2) + kIdx') % (n - 2)
        = (kIdx' + pairIdx' * (n - 2)) % (n - 2) := by rw [Nat.add_comm]
      _ = kIdx' % (n - 2) := Nat.add_mul_mod_self_right kIdx' pairIdx' (n - 2)
      _ = kIdx' := Nat.mod_eq_of_lt hkIdx'_lt

  have hkIdx_eq : kIdx = kIdx' := by
    calc kIdx
        = (pairIdx * (n - 2) + kIdx) % (n - 2) := hmod1.symm
      _ = (pairIdx' * (n - 2) + kIdx') % (n - 2) := by rw [heq_idx]
      _ = kIdx' := hmod2

  have hij_eq := pairIdx_injective hij hij' (hpairIdx ▸ hpairIdx' ▸ hpair_eq)

  have hk_eq : k = k' := by
    obtain ⟨hi_eq, hj_eq⟩ := hij_eq
    subst hi_eq hj_eq
    simp only [hkIdx, hkIdx'] at hkIdx_eq
    by_cases hk_lt_i : k.val < i.val
    · -- Case k < i
      simp only [hk_lt_i, ↓reduceIte] at hkIdx_eq
      by_cases hk'_lt_i : k'.val < i.val
      · -- k' < i: kIdx = k.val, kIdx' = k'.val
        simp only [hk'_lt_i, ↓reduceIte] at hkIdx_eq
        exact Fin.ext hkIdx_eq
      · -- k' ≥ i
        simp only [hk'_lt_i, ↓reduceIte] at hkIdx_eq
        by_cases hk'_lt_j : k'.val < j.val
        · -- i ≤ k' < j: kIdx' = k'.val - 1
          simp only [hk'_lt_j, ↓reduceIte] at hkIdx_eq
          have hk'_ge_i : k'.val ≥ i.val := Nat.not_lt.mp hk'_lt_i
          have : k.val < k'.val := Nat.lt_of_lt_of_le hk_lt_i hk'_ge_i
          omega
        · -- k' ≥ j: kIdx' = k'.val - 2
          simp only [hk'_lt_j, ↓reduceIte] at hkIdx_eq
          have hk'_ge_j : k'.val ≥ j.val := Nat.not_lt.mp hk'_lt_j
          have : k.val < i.val := hk_lt_i
          have : i.val < j.val := hij
          omega
    · -- Case k ≥ i
      simp only [hk_lt_i, ↓reduceIte] at hkIdx_eq
      by_cases hk_lt_j : k.val < j.val
      · -- Case i ≤ k < j
        simp only [hk_lt_j, ↓reduceIte] at hkIdx_eq
        by_cases hk'_lt_i : k'.val < i.val
        · -- k' < i: kIdx' = k'.val
          simp only [hk'_lt_i, ↓reduceIte] at hkIdx_eq
          have hk_ge_i : k.val ≥ i.val := Nat.not_lt.mp hk_lt_i
          have hkne : k.val ≠ i.val := fun h => hki (Fin.ext h)
          omega
        · simp only [hk'_lt_i, ↓reduceIte] at hkIdx_eq
          by_cases hk'_lt_j : k'.val < j.val
          · -- i ≤ k' < j: kIdx = k - 1, kIdx' = k' - 1
            simp only [hk'_lt_j, ↓reduceIte] at hkIdx_eq
            have hk_ge_i : k.val ≥ i.val := Nat.not_lt.mp hk_lt_i
            have hk'_ge_i : k'.val ≥ i.val := Nat.not_lt.mp hk'_lt_i
            have hkne : k.val ≠ i.val := fun h => hki (Fin.ext h)
            have hk'ne : k'.val ≠ i.val := fun h => hki' (Fin.ext h)
            omega
          · -- k' ≥ j: kIdx' = k' - 2
            simp only [hk'_lt_j, ↓reduceIte] at hkIdx_eq
            have hk'_ge_j : k'.val ≥ j.val := Nat.not_lt.mp hk'_lt_j
            have hk'ne_j : k'.val ≠ j.val := fun h => hkj' (Fin.ext h)
            have hk_ge_i : k.val ≥ i.val := Nat.not_lt.mp hk_lt_i
            have hkne : k.val ≠ i.val := fun h => hki (Fin.ext h)
            omega
      · -- Case k ≥ j
        simp only [hk_lt_j, ↓reduceIte] at hkIdx_eq
        by_cases hk'_lt_i : k'.val < i.val
        · -- k' < i
          simp only [hk'_lt_i, ↓reduceIte] at hkIdx_eq
          have hk_ge_j : k.val ≥ j.val := Nat.not_lt.mp hk_lt_j
          have hkne_j : k.val ≠ j.val := fun h => hkj (Fin.ext h)
          have : i.val < j.val := hij
          omega
        · simp only [hk'_lt_i, ↓reduceIte] at hkIdx_eq
          by_cases hk'_lt_j : k'.val < j.val
          · -- i ≤ k' < j
            simp only [hk'_lt_j, ↓reduceIte] at hkIdx_eq
            have hk_ge_j : k.val ≥ j.val := Nat.not_lt.mp hk_lt_j
            have hkne_j : k.val ≠ j.val := fun h => hkj (Fin.ext h)
            have hk'_ge_i : k'.val ≥ i.val := Nat.not_lt.mp hk'_lt_i
            have hk'ne : k'.val ≠ i.val := fun h => hki' (Fin.ext h)
            omega
          · -- k' ≥ j: kIdx = k - 2, kIdx' = k' - 2
            simp only [hk'_lt_j, ↓reduceIte] at hkIdx_eq
            have hk_ge_j : k.val ≥ j.val := Nat.not_lt.mp hk_lt_j
            have hk'_ge_j : k'.val ≥ j.val := Nat.not_lt.mp hk'_lt_j
            have hkne_j : k.val ≠ j.val := fun h => hkj (Fin.ext h)
            have hk'ne_j : k'.val ≠ j.val := fun h => hkj' (Fin.ext h)
            omega

  exact ⟨hij_eq.1, hij_eq.2, hk_eq⟩

/-- Key lemma: the semantic witness returns the correct value for commonNeighbor indices.
    This requires showing that the search finds the matching (i,j,k) tuple.

    Proof strategy: The search iterates through all (i', j', k') triples in List.finRange n.
    When it reaches (i, j, k), the conditions are satisfied and the index matches.
    The result is some (commonNeighborSem σ i j k).

    The key insight is that for any matching triple found by the search, if
    idx = auxOffset + commonNeighborIndex n i' j' k' hij', then the semantic value
    computed is commonNeighborSem σ i' j' k'. By injectivity of the index function,
    this equals commonNeighborSem σ i j k when the index matches. -/
lemma semanticMSWitness_cn (n : Nat) (σ : Assignment n) (auxOffset : Nat)
    (i j k : Fin n) (hij : i < j) (hki : k ≠ i) (hkj : k ≠ j) :
    semanticMSWitness n σ auxOffset (.aux (auxOffset + commonNeighborIndex n i j k hij)) =
    commonNeighborSem σ i j k := by
  have hge : ¬(auxOffset + commonNeighborIndex n i j k hij < auxOffset) := by omega
  unfold semanticMSWitness
  simp only [hge, ↓reduceIte]

  set idx := auxOffset + commonNeighborIndex n i j k hij with hidx


  let fk (i' j' : Fin n) (hij' : i' < j') := fun k' =>
    if _hk' : k' ≠ i' ∧ k' ≠ j' then
      if idx = auxOffset + commonNeighborIndex n i' j' k' hij'
      then some (commonNeighborSem σ i' j' k')
      else none
    else none

  have hk_cond : k ≠ i ∧ k ≠ j := ⟨hki, hkj⟩
  have hfk_match : fk i j hij k = some (commonNeighborSem σ i j k) := by
    simp only [fk]
    rw [dif_pos hk_cond]
    simp only [hidx, ↓reduceIte]

  have hk_search : ∃ b, (List.finRange n).findSome? (fk i j hij) = some b := by
    exact List.findSome?_exists_of_mem _ _ k (commonNeighborSem σ i j k)
      (List.mem_finRange k) hfk_match

  let fj (i' : Fin n) := fun j' =>
    if hij' : i' < j' then (List.finRange n).findSome? (fk i' j' hij')
    else none

  have hfj_match : fj i j = (List.finRange n).findSome? (fk i j hij) := by
    simp only [fj, hij, ↓reduceDIte]

  have hj_search : ∃ b, (List.finRange n).findSome? (fj i) = some b := by
    obtain ⟨b, hb⟩ := hk_search
    rw [← hfj_match] at hb
    exact List.findSome?_exists_of_mem _ _ j b (List.mem_finRange j) hb

  let fi := fun i' => (List.finRange n).findSome? (fj i')

  have hfi_match : fi i = (List.finRange n).findSome? (fj i) := rfl

  have hi_search : ∃ b, (List.finRange n).findSome? fi = some b := by
    obtain ⟨b, hb⟩ := hj_search
    exact List.findSome?_exists_of_mem _ _ i b (List.mem_finRange i) hb





  have hk_exact : (List.finRange n).findSome? (fk i j hij) = some (commonNeighborSem σ i j k) := by
    apply List.findSome?_unique _ _ k (commonNeighborSem σ i j k) (List.mem_finRange k) hfk_match
    intro k' _ hk'_ne
    simp only [fk]
    by_cases hk'i : k' = i
    · simp only [hk'i, ne_eq, not_true_eq_false, false_and, ↓reduceDIte]
    · by_cases hk'j : k' = j
      · simp only [hk'j, ne_eq, not_true_eq_false, and_false, ↓reduceDIte]
      · -- k' ≠ i and k' ≠ j, so first condition passes
        simp only [ne_eq, hk'i, not_false_eq_true, hk'j, and_self, ↓reduceDIte]
        simp only [hidx, ite_eq_right_iff]
        intro heq_idx
        have heq_cn : commonNeighborIndex n i j k' hij = commonNeighborIndex n i j k hij := by omega
        have ⟨_, _, hk_eq⟩ := commonNeighborIndex_injective hk'i hk'j hki hkj heq_cn
        exact absurd hk_eq hk'_ne

  have hj_exact : (List.finRange n).findSome? (fj i) = some (commonNeighborSem σ i j k) := by
    have hfj_val : fj i j = some (commonNeighborSem σ i j k) := by
      simp only [fj, hij, ↓reduceDIte, hk_exact]
    apply List.findSome?_unique _ _ j (commonNeighborSem σ i j k) (List.mem_finRange j) hfj_val
    intro j' _ hj'_ne
    simp only [fj]
    by_cases hij' : i < j'
    · -- i < j', so the k-search runs but doesn't find a matching index
      simp only [hij', ↓reduceDIte]
      rw [List.findSome?_all_none]
      intro k' _
      by_cases hk'i : k' = i
      · simp only [fk, hk'i, ne_eq, not_true_eq_false, false_and, dite_false]
      · by_cases hk'j' : k' = j'
        · simp only [fk, hk'j', ne_eq, not_true_eq_false, and_false, dite_false]
        · simp only [fk, ne_eq, hk'i, not_false_eq_true, hk'j', and_self, dite_true, hidx, ite_eq_right_iff]
          intro heq_idx
          have heq_cn : commonNeighborIndex n i j' k' hij' = commonNeighborIndex n i j k hij := by omega
          have ⟨_, hj_eq, _⟩ := commonNeighborIndex_injective hk'i hk'j' hki hkj heq_cn
          exact absurd hj_eq hj'_ne
    · -- ¬(i < j'), so fj returns none directly
      simp only [hij', ↓reduceDIte]

  have hi_exact : (List.finRange n).findSome? fi = some (commonNeighborSem σ i j k) := by
    have hfi_val : fi i = some (commonNeighborSem σ i j k) := by
      simp only [fi, hj_exact]
    apply List.findSome?_unique _ _ i (commonNeighborSem σ i j k) (List.mem_finRange i) hfi_val
    intro i' _ hi'_ne
    simp only [fi]
    rw [List.findSome?_all_none]
    intro j' _
    simp only [fj]
    by_cases hij' : i' < j'
    · -- i' < j', so the k-search runs
      simp only [hij', ↓reduceDIte]
      rw [List.findSome?_all_none]
      intro k' _
      by_cases hk'i' : k' = i'
      · simp only [fk, hk'i', ne_eq, not_true_eq_false, false_and, dite_false]
      · by_cases hk'j' : k' = j'
        · simp only [fk, hk'j', ne_eq, not_true_eq_false, and_false, dite_false]
        · simp only [fk, ne_eq, hk'i', not_false_eq_true, hk'j', and_self, dite_true, hidx, ite_eq_right_iff]
          intro heq_idx
          have heq_cn : commonNeighborIndex n i' j' k' hij' = commonNeighborIndex n i j k hij := by omega
          have ⟨hi_eq, _, _⟩ := commonNeighborIndex_injective hk'i' hk'j' hki hkj heq_cn
          exact absurd hi_eq hi'_ne
    · -- ¬(i' < j'), so fj returns none directly
      simp only [hij', ↓reduceDIte]

  rw [hi_exact]

/-- Injectivity of noCommonNeighborIndex -/
lemma noCommonNeighborIndex_injective {n : Nat} {i j i' j' : Fin n}
    {hij : i < j} {hij' : i' < j'}
    (heq : noCommonNeighborIndex n i j hij = noCommonNeighborIndex n i' j' hij') :
    i = i' ∧ j = j' := by
  unfold noCommonNeighborIndex at heq
  have hpair_eq : i.val * (2 * n - i.val - 1) / 2 + (j.val - i.val - 1) =
                  i'.val * (2 * n - i'.val - 1) / 2 + (j'.val - i'.val - 1) :=
    Nat.add_left_cancel heq
  exact pairIdx_injective hij hij' hpair_eq

/-- noCommonNeighborIndex is always >= tripleCount n -/
lemma noCommonNeighborIndex_ge_tripleCount {n : Nat} (i j : Fin n) (hij : i < j) :
    noCommonNeighborIndex n i j hij ≥ tripleCount n := by
  unfold noCommonNeighborIndex
  simp only [ge_iff_le, le_add_iff_nonneg_right]
  exact Nat.zero_le _

/-- The pairIdx is bounded by pairCount -/
lemma pairIdx_lt_pairCount {n : Nat} (i j : Fin n) (hij : i < j) :
    i.val * (2 * n - i.val - 1) / 2 + (j.val - i.val - 1) < n * (n - 1) / 2 := by
  have hi : i.val < n := i.isLt
  have hj : j.val < n := j.isLt
  have hn2 : n ≥ 2 := by omega
  have hi' : i.val ≤ n - 2 := by omega
  have hj' : j.val ≤ n - 1 := by omega
  have h_bound1 : 2 * n ≥ i.val + 1 := by omega
  have h_bound2 : j.val ≥ i.val + 1 := by omega
  have h_bound3 : n ≥ 1 := by omega


  have h_goal_int : (i.val : Int) * (2 * n - i.val - 1) + 2 * (j.val - i.val - 1) < (n : Int) * (n - 1) := by
    nlinarith [sq_nonneg (i.val : Int), sq_nonneg (n - i.val - 1 : Int), sq_nonneg (n - j.val : Int)]

  have h_cast1 : ((2 * n - i.val - 1 : Nat) : Int) = (2 * n : Int) - i.val - 1 := by
    have : 2 * n - i.val - 1 = 2 * n - (i.val + 1) := by omega
    simp only [this, Nat.cast_sub h_bound1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
    ring
  have h_cast2 : ((j.val - i.val - 1 : Nat) : Int) = (j.val : Int) - i.val - 1 := by
    have : j.val - i.val - 1 = j.val - (i.val + 1) := by omega
    simp only [this, Nat.cast_sub h_bound2, Nat.cast_add, Nat.cast_one]
    ring
  have h_cast3 : ((n - 1 : Nat) : Int) = (n : Int) - 1 := by
    rw [Nat.cast_sub h_bound3, Nat.cast_one]

  have h_lhs_cast : ((i.val * (2 * n - i.val - 1) + 2 * (j.val - i.val - 1) : Nat) : Int) =
                    (i.val : Int) * (2 * n - i.val - 1) + 2 * (j.val - i.val - 1) := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h_cast1, h_cast2]
  have h_rhs_cast : ((n * (n - 1) : Nat) : Int) = (n : Int) * (n - 1) := by
    simp only [Nat.cast_mul, h_cast3]

  have h_casted : ((i.val * (2 * n - i.val - 1) + 2 * (j.val - i.val - 1) : Nat) : Int) < ((n * (n - 1) : Nat) : Int) := by
    rw [h_lhs_cast, h_rhs_cast]
    exact h_goal_int

  have h_numerator : i.val * (2 * n - i.val - 1) + 2 * (j.val - i.val - 1) < n * (n - 1) := by
    exact_mod_cast h_casted

  have h_lhs_even : 2 ∣ i.val * (2 * n - i.val - 1) := by
    have h_cases : i.val % 2 = 0 ∨ i.val % 2 = 1 := Nat.mod_two_eq_zero_or_one i.val
    rcases h_cases with h_even | h_odd
    · have hi_even : 2 ∣ i.val := Nat.dvd_of_mod_eq_zero h_even
      exact Nat.dvd_trans hi_even (Nat.dvd_mul_right i.val _)
    · have h_other : (2 * n - i.val - 1) % 2 = 0 := by omega
      have h_other_even : 2 ∣ (2 * n - i.val - 1) := Nat.dvd_of_mod_eq_zero h_other
      rw [Nat.mul_comm]
      exact Nat.dvd_trans h_other_even (Nat.dvd_mul_right _ _)

  have h_rhs_even : 2 ∣ n * (n - 1) := by
    have h_cases : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
    rcases h_cases with h_even | h_odd
    · have hn_even : 2 ∣ n := Nat.dvd_of_mod_eq_zero h_even
      exact Nat.dvd_trans hn_even (Nat.dvd_mul_right n _)
    · have h_other : (n - 1) % 2 = 0 := by omega
      have h_other_even : 2 ∣ (n - 1) := Nat.dvd_of_mod_eq_zero h_other
      rw [Nat.mul_comm]
      exact Nat.dvd_trans h_other_even (Nat.dvd_mul_right _ _)

  have h_div : i.val * (2 * n - i.val - 1) / 2 + (j.val - i.val - 1) < n * (n - 1) / 2 := by
    have hdiv_eq : (i.val * (2 * n - i.val - 1) + 2 * (j.val - i.val - 1)) / 2 =
                   i.val * (2 * n - i.val - 1) / 2 + (j.val - i.val - 1) := by
      rw [Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
    have h2 : (i.val * (2 * n - i.val - 1) + 2 * (j.val - i.val - 1)) / 2 < n * (n - 1) / 2 :=
      Nat.div_lt_div_of_lt_of_dvd h_rhs_even h_numerator
    rw [hdiv_eq] at h2
    exact h2
  exact h_div

/-- The kIdx is bounded by n - 2 -/
lemma kIdx_lt_n_minus_2 {n : Nat} (i j k : Fin n) (hij : i < j) (hki : k ≠ i) (hkj : k ≠ j) :
    (if k.val < i.val then k.val else if k.val < j.val then k.val - 1 else k.val - 2) < n - 2 := by
  have hi : i.val < n := i.isLt
  have hj : j.val < n := j.isLt
  have hk : k.val < n := k.isLt
  have hij' : i.val < j.val := hij
  have hki' : k.val ≠ i.val := fun h => hki (Fin.ext h)
  have hkj' : k.val ≠ j.val := fun h => hkj (Fin.ext h)
  by_cases hki'' : k.val < i.val
  · simp only [hki'', ↓reduceIte]
    omega
  · simp only [hki'', ↓reduceIte]
    by_cases hkj'' : k.val < j.val
    · simp only [hkj'', ↓reduceIte]
      omega
    · simp only [hkj'', ↓reduceIte]
      omega

/-- commonNeighborIndex is always < tripleCount n -/
lemma commonNeighborIndex_lt_tripleCount {n : Nat} (i j k : Fin n) (hij : i < j)
    (hki : k ≠ i) (hkj : k ≠ j) :
    commonNeighborIndex n i j k hij < tripleCount n := by
  unfold commonNeighborIndex tripleCount pairCount
  have hpair := pairIdx_lt_pairCount i j hij
  have hkidx := kIdx_lt_n_minus_2 i j k hij hki hkj
  have hn : n ≥ 2 := by have := i.isLt; have := j.isLt; omega
  set pairIdx := i.val * (2 * n - i.val - 1) / 2 + (j.val - i.val - 1) with hpidx
  set kIdx := if k.val < i.val then k.val else if k.val < j.val then k.val - 1 else k.val - 2 with hkidx_eq
  have hpair_succ : pairIdx + 1 ≤ n * (n - 1) / 2 := by omega
  have h1 : pairIdx * (n - 2) + kIdx < (pairIdx + 1) * (n - 2) := by
    have heq : (pairIdx + 1) * (n - 2) = pairIdx * (n - 2) + 1 * (n - 2) := Nat.add_mul pairIdx 1 (n - 2)
    simp only [Nat.one_mul] at heq
    omega
  have h2 : (pairIdx + 1) * (n - 2) ≤ n * (n - 1) / 2 * (n - 2) :=
    Nat.mul_le_mul_right _ hpair_succ
  exact Nat.lt_of_lt_of_le h1 h2

/-- noCommonNeighborIndex is always < diameterIncreasingStart n -/
lemma noCommonNeighborIndex_lt_diameterIncreasingStart {n : Nat} (i j : Fin n) (hij : i < j) :
    noCommonNeighborIndex n i j hij < diameterIncreasingStart n := by
  unfold noCommonNeighborIndex diameterIncreasingStart pairCount
  have hpair := pairIdx_lt_pairCount i j hij
  exact Nat.add_lt_add_left hpair (tripleCount n)

/-- diameterIncreasingIndex is always >= diameterIncreasingStart n -/
lemma diameterIncreasingIndex_ge_diameterIncreasingStart {n : Nat} (i j k : Fin n) (hij : i < j)
    (dir : Bool) :
    diameterIncreasingIndex n i j k hij dir ≥ diameterIncreasingStart n := by
  unfold diameterIncreasingIndex
  simp only [ge_iff_le]
  calc diameterIncreasingStart n
      ≤ diameterIncreasingStart n + (i.val * (2 * n - i.val - 1) / 2 + (j.val - i.val - 1)) * (2 * (n - 2)) :=
          Nat.le_add_right _ _
    _ ≤ diameterIncreasingStart n + (i.val * (2 * n - i.val - 1) / 2 + (j.val - i.val - 1)) * (2 * (n - 2)) +
          (if dir = true then 0 else n - 2) := Nat.le_add_right _ _
    _ ≤ diameterIncreasingStart n + (i.val * (2 * n - i.val - 1) / 2 + (j.val - i.val - 1)) * (2 * (n - 2)) +
          (if dir = true then 0 else n - 2) +
          (if k.val < i.val then k.val else if k.val < j.val then k.val - 1 else k.val - 2) :=
          Nat.le_add_right _ _

/-- kIdx is injective in k given i and j -/
lemma kIdx_injective {n : Nat} {i j k k' : Fin n} (hij : i < j)
    (hki : k ≠ i) (hkj : k ≠ j) (hk'i : k' ≠ i) (hk'j : k' ≠ j)
    (heq : (if k.val < i.val then k.val else if k.val < j.val then k.val - 1 else k.val - 2) =
           (if k'.val < i.val then k'.val else if k'.val < j.val then k'.val - 1 else k'.val - 2)) :
    k = k' := by
  have hki' : k.val ≠ i.val := fun h => hki (Fin.ext h)
  have hkj' : k.val ≠ j.val := fun h => hkj (Fin.ext h)
  have hk'i' : k'.val ≠ i.val := fun h => hk'i (Fin.ext h)
  have hk'j' : k'.val ≠ j.val := fun h => hk'j (Fin.ext h)
  have hij' : i.val < j.val := hij
  by_cases hk_lt_i : k.val < i.val
  · -- k < i
    simp only [hk_lt_i, ↓reduceIte] at heq
    by_cases hk'_lt_i : k'.val < i.val
    · -- k' < i: kIdx = k.val, kIdx' = k'.val
      simp only [hk'_lt_i, ↓reduceIte] at heq
      exact Fin.ext heq
    · -- k' >= i
      simp only [hk'_lt_i, ↓reduceIte] at heq
      by_cases hk'_lt_j : k'.val < j.val
      · -- i <= k' < j: kIdx' = k'.val - 1
        simp only [hk'_lt_j, ↓reduceIte] at heq
        omega
      · -- k' >= j: kIdx' = k'.val - 2
        simp only [hk'_lt_j, ↓reduceIte] at heq
        omega
  · -- k >= i
    simp only [hk_lt_i, ↓reduceIte] at heq
    by_cases hk_lt_j : k.val < j.val
    · -- i <= k < j: kIdx = k.val - 1
      simp only [hk_lt_j, ↓reduceIte] at heq
      by_cases hk'_lt_i : k'.val < i.val
      · -- k' < i: kIdx' = k'.val
        simp only [hk'_lt_i, ↓reduceIte] at heq
        omega
      · simp only [hk'_lt_i, ↓reduceIte] at heq
        by_cases hk'_lt_j : k'.val < j.val
        · -- i <= k' < j: kIdx' = k'.val - 1
          simp only [hk'_lt_j, ↓reduceIte] at heq
          omega
        · -- k' >= j: kIdx' = k'.val - 2
          simp only [hk'_lt_j, ↓reduceIte] at heq
          omega
    · -- k >= j: kIdx = k.val - 2
      simp only [hk_lt_j, ↓reduceIte] at heq
      by_cases hk'_lt_i : k'.val < i.val
      · simp only [hk'_lt_i, ↓reduceIte] at heq
        omega
      · simp only [hk'_lt_i, ↓reduceIte] at heq
        by_cases hk'_lt_j : k'.val < j.val
        · simp only [hk'_lt_j, ↓reduceIte] at heq
          omega
        · simp only [hk'_lt_j, ↓reduceIte] at heq
          omega

/-- Helper: if base + p*s + x = base + q*s + y and x,y < s, then p = q and x = y -/
private lemma mul_add_eq_mul_add_of_lt {p q x y s : Nat} (hs : s > 0) (hx : x < s) (hy : y < s)
    (heq : p * s + x = q * s + y) : p = q ∧ x = y := by
  have hdiv : (p * s + x) / s = p := by
    rw [Nat.add_comm (p * s) x, Nat.add_mul_div_right _ _ hs]
    simp [Nat.div_eq_of_lt hx]
  have hdiv' : (q * s + y) / s = q := by
    rw [Nat.add_comm (q * s) y, Nat.add_mul_div_right _ _ hs]
    simp [Nat.div_eq_of_lt hy]
  have hp_eq_q : p = q := by
    calc p = (p * s + x) / s := hdiv.symm
      _ = (q * s + y) / s := by rw [heq]
      _ = q := hdiv'
  have hx_eq_y : x = y := by
    have h : q * s + x = q * s + y := by rw [← heq]; exact congrFun (congrArg HAdd.hAdd (congrFun (congrArg HMul.hMul (id (Eq.symm hp_eq_q))) s)) x
    omega
  exact ⟨hp_eq_q, hx_eq_y⟩

/-- diameterIncreasingIndex is injective: equal indices imply equal (i,j,k,dir).
    Requires n ≥ 3 because for n = 2, the function is constant.
    Also requires k ≠ i, k ≠ j (and same for k') for kIdx to be injective. -/
lemma diameterIncreasingIndex_injective {n : Nat} {i j i' j' : Fin n} {k k' : Fin n}
    {hij : i < j} {hij' : i' < j'} {dir dir' : Bool}
    (hn3 : n ≥ 3)
    (hki : k ≠ i) (hkj : k ≠ j) (hki' : k' ≠ i') (hkj' : k' ≠ j')
    (heq : diameterIncreasingIndex n i j k hij dir = diameterIncreasingIndex n i' j' k' hij' dir') :
    i = i' ∧ j = j' ∧ k = k' ∧ dir = dir' := by
  have hi : i.val < n := i.isLt
  have hj : j.val < n := j.isLt
  have hi' : i'.val < n := i'.isLt
  have hj' : j'.val < n := j'.isLt
  have hk : k.val < n := k.isLt
  have hk' : k'.val < n := k'.isLt
  have hn : n ≥ 2 := by omega
  have hij_val : i.val < j.val := hij
  have hij'_val : i'.val < j'.val := hij'

  let stride := 2 * (n - 2)
  have hstride_pos : stride > 0 := by omega

  let pairIdx := i.val * (2 * n - i.val - 1) / 2 + (j.val - i.val - 1)
  let pairIdx' := i'.val * (2 * n - i'.val - 1) / 2 + (j'.val - i'.val - 1)

  cases hd : dir <;> cases hd' : dir'

  · -- Unfold for this case
    unfold diameterIncreasingIndex at heq
    simp only [hd, hd'] at heq
    let kIdx := if k.val < i.val then k.val else if k.val < j.val then k.val - 1 else k.val - 2
    let kIdx' := if k'.val < i'.val then k'.val else if k'.val < j'.val then k'.val - 1 else k'.val - 2
    let offset := (n - 2) + kIdx
    let offset' := (n - 2) + kIdx'
    have hkIdx_lt : kIdx < n - 2 := by simp only [kIdx]; split_ifs <;> omega
    have hkIdx'_lt : kIdx' < n - 2 := by simp only [kIdx']; split_ifs <;> omega
    have hoffset_lt : offset < stride := by simp only [offset, stride, kIdx]; split_ifs <;> omega
    have hoffset'_lt : offset' < stride := by simp only [offset', stride, kIdx']; split_ifs <;> omega
    have heq' : pairIdx * stride + offset = pairIdx' * stride + offset' := by
      simp only [offset, offset', stride, kIdx, kIdx', pairIdx, pairIdx'] at heq ⊢
      omega
    have ⟨hpair_eq, hoffset_eq⟩ := mul_add_eq_mul_add_of_lt hstride_pos hoffset_lt hoffset'_lt heq'
    have hij_eq := pairIdx_injective hij hij' hpair_eq
    obtain ⟨hi_eq, hj_eq⟩ := hij_eq
    have hk_eq : k = k' := by
      have hkIdx_eq : kIdx = kIdx' := by simp only [offset, offset'] at hoffset_eq; omega
      subst hi_eq hj_eq
      have hki_val : k.val ≠ i.val := fun h => hki (Fin.ext h)
      have hkj_val : k.val ≠ j.val := fun h => hkj (Fin.ext h)
      have hki'_val : k'.val ≠ i.val := fun h => hki' (Fin.ext h)
      have hkj'_val : k'.val ≠ j.val := fun h => hkj' (Fin.ext h)
      simp only [kIdx, kIdx'] at hkIdx_eq
      apply Fin.ext
      by_cases h1 : k.val < i.val <;> by_cases h2 : k.val < j.val <;>
      by_cases h3 : k'.val < i.val <;> by_cases h4 : k'.val < j.val <;>
      simp only [h1, h2, h3, h4, ↓reduceIte] at hkIdx_eq <;> omega
    exact ⟨hi_eq, hj_eq, hk_eq, rfl⟩

  · unfold diameterIncreasingIndex at heq
    simp only [hd, hd', ↓reduceIte] at heq
    let kIdx := if k.val < i.val then k.val else if k.val < j.val then k.val - 1 else k.val - 2
    let kIdx' := if k'.val < i'.val then k'.val else if k'.val < j'.val then k'.val - 1 else k'.val - 2
    let offset := (n - 2) + kIdx   -- ≥ n - 2
    let offset' := kIdx'            -- < n - 2
    have hkIdx_lt : kIdx < n - 2 := by simp only [kIdx]; split_ifs <;> omega
    have hkIdx'_lt : kIdx' < n - 2 := by simp only [kIdx']; split_ifs <;> omega
    have hoffset_lt : offset < stride := by simp only [offset, stride, kIdx]; split_ifs <;> omega
    have hoffset'_lt : offset' < stride := by simp only [offset', stride, kIdx']; split_ifs <;> omega
    have heq' : pairIdx * stride + offset = pairIdx' * stride + offset' := by
      simp only [offset, offset']
      have heq2 : diameterIncreasingStart n + pairIdx * stride + (n - 2) + kIdx =
                  diameterIncreasingStart n + pairIdx' * stride + kIdx' := by
        simp only [pairIdx, pairIdx', stride, kIdx, kIdx'] at heq ⊢
        convert heq using 2
      omega
    have ⟨_, hoffset_eq⟩ := mul_add_eq_mul_add_of_lt hstride_pos hoffset_lt hoffset'_lt heq'
    simp only [offset, offset', kIdx, kIdx'] at hoffset_eq
    omega

  · unfold diameterIncreasingIndex at heq
    simp only [hd, hd', ↓reduceIte] at heq
    let kIdx := if k.val < i.val then k.val else if k.val < j.val then k.val - 1 else k.val - 2
    let kIdx' := if k'.val < i'.val then k'.val else if k'.val < j'.val then k'.val - 1 else k'.val - 2
    let offset := kIdx              -- < n - 2
    let offset' := (n - 2) + kIdx'  -- ≥ n - 2
    have hkIdx_lt : kIdx < n - 2 := by simp only [kIdx]; split_ifs <;> omega
    have hkIdx'_lt : kIdx' < n - 2 := by simp only [kIdx']; split_ifs <;> omega
    have hoffset_lt : offset < stride := by simp only [offset, stride, kIdx]; split_ifs <;> omega
    have hoffset'_lt : offset' < stride := by simp only [offset', stride, kIdx']; split_ifs <;> omega
    have heq' : pairIdx * stride + offset = pairIdx' * stride + offset' := by
      simp only [offset, offset']
      have heq2 : diameterIncreasingStart n + pairIdx * stride + kIdx =
                  diameterIncreasingStart n + pairIdx' * stride + (n - 2) + kIdx' := by
        simp only [pairIdx, pairIdx', stride, kIdx, kIdx'] at heq ⊢
        convert heq using 2
      omega
    have ⟨_, hoffset_eq⟩ := mul_add_eq_mul_add_of_lt hstride_pos hoffset_lt hoffset'_lt heq'
    simp only [offset, offset', kIdx, kIdx'] at hoffset_eq
    omega

  · unfold diameterIncreasingIndex at heq
    simp only [hd, hd', ↓reduceIte] at heq
    let kIdx := if k.val < i.val then k.val else if k.val < j.val then k.val - 1 else k.val - 2
    let kIdx' := if k'.val < i'.val then k'.val else if k'.val < j'.val then k'.val - 1 else k'.val - 2
    let offset := kIdx
    let offset' := kIdx'
    have hkIdx_lt : kIdx < n - 2 := by simp only [kIdx]; split_ifs <;> omega
    have hkIdx'_lt : kIdx' < n - 2 := by simp only [kIdx']; split_ifs <;> omega
    have hoffset_lt : offset < stride := by simp only [offset, stride, kIdx]; split_ifs <;> omega
    have hoffset'_lt : offset' < stride := by simp only [offset', stride, kIdx']; split_ifs <;> omega
    have heq' : pairIdx * stride + offset = pairIdx' * stride + offset' := by
      simp only [offset, offset', stride, kIdx, kIdx', pairIdx, pairIdx'] at heq ⊢
      omega
    have ⟨hpair_eq, hoffset_eq⟩ := mul_add_eq_mul_add_of_lt hstride_pos hoffset_lt hoffset'_lt heq'
    have hij_eq := pairIdx_injective hij hij' hpair_eq
    obtain ⟨hi_eq, hj_eq⟩ := hij_eq
    have hk_eq : k = k' := by
      have hkIdx_eq : kIdx = kIdx' := by simp only [offset, offset'] at hoffset_eq; omega
      subst hi_eq hj_eq
      have hki_val : k.val ≠ i.val := fun h => hki (Fin.ext h)
      have hkj_val : k.val ≠ j.val := fun h => hkj (Fin.ext h)
      have hki'_val : k'.val ≠ i.val := fun h => hki' (Fin.ext h)
      have hkj'_val : k'.val ≠ j.val := fun h => hkj' (Fin.ext h)
      simp only [kIdx, kIdx'] at hkIdx_eq
      apply Fin.ext
      by_cases h1 : k.val < i.val <;> by_cases h2 : k.val < j.val <;>
      by_cases h3 : k'.val < i.val <;> by_cases h4 : k'.val < j.val <;>
      simp only [h1, h2, h3, h4, ↓reduceIte] at hkIdx_eq <;> omega
    exact ⟨hi_eq, hj_eq, hk_eq, rfl⟩

/-- Key lemma: the semantic witness returns the correct value for noCommonNeighbor indices -/
lemma semanticMSWitness_ncn (n : Nat) (σ : Assignment n) (auxOffset : Nat)
    (i j : Fin n) (hij : i < j) :
    semanticMSWitness n σ auxOffset (.aux (auxOffset + noCommonNeighborIndex n i j hij)) =
    noCommonNeighborSem σ i j := by
  have hge : ¬(auxOffset + noCommonNeighborIndex n i j hij < auxOffset) := by omega
  unfold semanticMSWitness
  simp only [hge, ↓reduceIte]

  set idx := auxOffset + noCommonNeighborIndex n i j hij with hidx


  have hcn_none : (List.finRange n).findSome? (fun i' =>
      (List.finRange n).findSome? (fun j' =>
        if hij' : i' < j' then
          (List.finRange n).findSome? (fun k' =>
            if hk' : k' ≠ i' ∧ k' ≠ j' then
              if idx = auxOffset + commonNeighborIndex n i' j' k' hij'
              then some (commonNeighborSem σ i' j' k')
              else none
            else none)
        else none)) = none := by
    have hncn_ge := noCommonNeighborIndex_ge_tripleCount i j hij
    rw [List.findSome?_all_none]
    intro i' _
    rw [List.findSome?_all_none]
    intro j' _
    by_cases hij' : i' < j'
    · simp only [hij', ↓reduceDIte]
      rw [List.findSome?_all_none]
      intro k' _
      by_cases hk' : k' ≠ i' ∧ k' ≠ j'
      · rw [dif_pos hk']
        have hcn_lt := commonNeighborIndex_lt_tripleCount i' j' k' hij' hk'.1 hk'.2
        have hne : idx ≠ auxOffset + commonNeighborIndex n i' j' k' hij' := by
          simp only [hidx]
          omega
        simp only [hne, ↓reduceIte]
      · simp only [hk', dite_false]
    · simp only [hij', ↓reduceDIte]

  simp only [hcn_none]


  let fj (i' : Fin n) := fun j' =>
    if hij' : i' < j' then
      if idx = auxOffset + noCommonNeighborIndex n i' j' hij'
      then some (noCommonNeighborSem σ i' j')
      else none
    else none

  have hfj_match : fj i j = some (noCommonNeighborSem σ i j) := by
    simp only [fj]
    rw [dif_pos hij]
    simp only [hidx, ↓reduceIte]

  have hj_search : ∃ b, (List.finRange n).findSome? (fj i) = some b := by
    exact List.findSome?_exists_of_mem _ _ j (noCommonNeighborSem σ i j)
      (List.mem_finRange j) hfj_match

  let fi := fun i' => (List.finRange n).findSome? (fj i')

  have hi_search : ∃ b, (List.finRange n).findSome? fi = some b := by
    obtain ⟨b, hb⟩ := hj_search
    exact List.findSome?_exists_of_mem _ _ i b (List.mem_finRange i) hb

  have hj_exact : (List.finRange n).findSome? (fj i) = some (noCommonNeighborSem σ i j) := by
    apply List.findSome?_unique _ _ j (noCommonNeighborSem σ i j) (List.mem_finRange j) hfj_match
    intro j' _ hj'_ne
    simp only [fj]
    by_cases hij' : i < j'
    · rw [dif_pos hij']
      have hne : idx ≠ auxOffset + noCommonNeighborIndex n i j' hij' := by
        simp only [hidx]
        intro heq
        have heq' : noCommonNeighborIndex n i j hij = noCommonNeighborIndex n i j' hij' := by omega
        have ⟨_, hj_eq⟩ := noCommonNeighborIndex_injective heq'
        exact absurd hj_eq.symm hj'_ne
      simp only [hne, ↓reduceIte]
    · simp only [hij', ↓reduceDIte]

  have hi_exact : (List.finRange n).findSome? fi = some (noCommonNeighborSem σ i j) := by
    have hfi_val : fi i = some (noCommonNeighborSem σ i j) := by
      simp only [fi, hj_exact]
    apply List.findSome?_unique _ _ i (noCommonNeighborSem σ i j) (List.mem_finRange i) hfi_val
    intro i' _ hi'_ne
    simp only [fi]
    rw [List.findSome?_all_none]
    intro j' _
    simp only [fj]
    by_cases hij' : i' < j'
    · rw [dif_pos hij']
      have hne : idx ≠ auxOffset + noCommonNeighborIndex n i' j' hij' := by
        simp only [hidx]
        intro heq
        have heq' : noCommonNeighborIndex n i j hij = noCommonNeighborIndex n i' j' hij' := by omega
        have ⟨hi_eq, _⟩ := noCommonNeighborIndex_injective heq'
        exact absurd hi_eq.symm hi'_ne
      simp only [hne, ↓reduceIte]
    · simp only [hij', ↓reduceDIte]

  rw [hi_exact]

/-- Key lemma: the semantic witness returns the correct value for diameterIncreasing indices -/
lemma semanticMSWitness_di (n : Nat) (σ : Assignment n) (auxOffset : Nat)
    (i j k : Fin n) (hij : i < j) (dir : Bool) (hki : k ≠ i) (hkj : k ≠ j) :
    semanticMSWitness n σ auxOffset (.aux (auxOffset + diameterIncreasingIndex n i j k hij dir)) =
    diameterIncreasingSem σ i j k dir := by
  have hn3 : n ≥ 3 := by
    have hki' : k.val ≠ i.val := fun h => hki (Fin.ext h)
    have hkj' : k.val ≠ j.val := fun h => hkj (Fin.ext h)
    omega
  have hge : ¬(auxOffset + diameterIncreasingIndex n i j k hij dir < auxOffset) := by omega
  unfold semanticMSWitness
  simp only [hge, ↓reduceIte]

  set idx := auxOffset + diameterIncreasingIndex n i j k hij dir with hidx

  have hdi_ge := diameterIncreasingIndex_ge_diameterIncreasingStart i j k hij dir

  have hcn_none : (List.finRange n).findSome? (fun i' =>
      (List.finRange n).findSome? (fun j' =>
        if hij' : i' < j' then
          (List.finRange n).findSome? (fun k' =>
            if hk' : k' ≠ i' ∧ k' ≠ j' then
              if idx = auxOffset + commonNeighborIndex n i' j' k' hij'
              then some (commonNeighborSem σ i' j' k')
              else none
            else none)
        else none)) = none := by
    rw [List.findSome?_all_none]
    intro i' _
    rw [List.findSome?_all_none]
    intro j' _
    by_cases hij' : i' < j'
    · simp only [hij', ↓reduceDIte]
      rw [List.findSome?_all_none]
      intro k' _
      by_cases hk' : k' ≠ i' ∧ k' ≠ j'
      · rw [dif_pos hk']
        have hcn_lt := commonNeighborIndex_lt_tripleCount i' j' k' hij' hk'.1 hk'.2
        have hne : idx ≠ auxOffset + commonNeighborIndex n i' j' k' hij' := by
          simp only [hidx]
          unfold diameterIncreasingStart at hdi_ge
          omega
        simp only [hne, ↓reduceIte]
      · simp only [hk', dite_false]
    · simp only [hij', ↓reduceDIte]

  simp only [hcn_none]

  have hncn_none : (List.finRange n).findSome? (fun i' =>
      (List.finRange n).findSome? (fun j' =>
        if hij' : i' < j' then
          if idx = auxOffset + noCommonNeighborIndex n i' j' hij'
          then some (noCommonNeighborSem σ i' j')
          else none
        else none)) = none := by
    rw [List.findSome?_all_none]
    intro i' _
    rw [List.findSome?_all_none]
    intro j' _
    by_cases hij' : i' < j'
    · simp only [hij', ↓reduceDIte]
      have hncn_lt := noCommonNeighborIndex_lt_diameterIncreasingStart i' j' hij'
      have hne : idx ≠ auxOffset + noCommonNeighborIndex n i' j' hij' := by
        simp only [hidx]
        omega
      simp only [hne, ↓reduceIte]
    · simp only [hij', ↓reduceDIte]

  simp only [hncn_none]


  let fk (i' j' : Fin n) (hij' : i' < j') := fun k' =>
    if k' ≠ i' ∧ k' ≠ j' then
      if idx = auxOffset + diameterIncreasingIndex n i' j' k' hij' true
      then some (diameterIncreasingSem σ i' j' k' true)
      else if idx = auxOffset + diameterIncreasingIndex n i' j' k' hij' false
      then some (diameterIncreasingSem σ i' j' k' false)
      else none
    else none

  let fj (i' : Fin n) := fun j' =>
    if hij' : i' < j' then
      (List.finRange n).findSome? (fk i' j' hij')
    else none

  let fi := fun i' => (List.finRange n).findSome? (fj i')

  have hdi_true_ne_false : diameterIncreasingIndex n i j k hij true ≠ diameterIncreasingIndex n i j k hij false := by
    unfold diameterIncreasingIndex
    have hkidx := kIdx_lt_n_minus_2 i j k hij hki hkj
    have hn : n ≥ 2 := by
      have := i.isLt
      have := j.isLt
      omega
    simp only [↓reduceIte]
    let pairIdx := i.val * (2 * n - i.val - 1) / 2 + (j.val - i.val - 1)
    let kIdx := if k.val < i.val then k.val else if k.val < j.val then k.val - 1 else k.val - 2
    let base := diameterIncreasingStart n + pairIdx * (2 * (n - 2))
    have htrue : base + 0 + kIdx = base + kIdx := by omega
    have hfalse : base + (n - 2) + kIdx > base + kIdx := by omega
    intro heq
    have : base + 0 + kIdx = base + (n - 2) + kIdx := heq
    omega

  have hfk_match : fk i j hij k = some (diameterIncreasingSem σ i j k dir) := by
    simp only [fk]
    rw [if_pos ⟨hki, hkj⟩]
    cases hdir : dir
    · -- dir = false
      have hne_true : auxOffset + diameterIncreasingIndex n i j k hij false ≠
                      auxOffset + diameterIncreasingIndex n i j k hij true := by
        omega
      simp only [hidx, hdir, hne_true, ↓reduceIte]
    · -- dir = true
      simp only [hidx, ↓reduceIte, hdir]

  have hk_search : ∃ b, (List.finRange n).findSome? (fk i j hij) = some b := by
    exact List.findSome?_exists_of_mem _ _ k (diameterIncreasingSem σ i j k dir)
      (List.mem_finRange k) hfk_match

  have hfj_match : fj i j = some (diameterIncreasingSem σ i j k dir) := by
    simp only [fj]
    rw [dif_pos hij]
    apply List.findSome?_unique _ _ k (diameterIncreasingSem σ i j k dir) (List.mem_finRange k) hfk_match
    intro k' _ hk'_ne
    simp only [fk]
    by_cases hk' : k' ≠ i ∧ k' ≠ j
    · rw [if_pos hk']
      have hne_true : idx ≠ auxOffset + diameterIncreasingIndex n i j k' hij true := by
        simp only [hidx]
        intro heq
        have heq' : diameterIncreasingIndex n i j k hij dir = diameterIncreasingIndex n i j k' hij true := by omega
        have ⟨_, _, hk_eq, _⟩ := diameterIncreasingIndex_injective hn3 hki hkj hk'.1 hk'.2 heq'
        exact absurd hk_eq.symm hk'_ne
      have hne_false : idx ≠ auxOffset + diameterIncreasingIndex n i j k' hij false := by
        simp only [hidx]
        intro heq
        have heq' : diameterIncreasingIndex n i j k hij dir = diameterIncreasingIndex n i j k' hij false := by omega
        have ⟨_, _, hk_eq, _⟩ := diameterIncreasingIndex_injective hn3 hki hkj hk'.1 hk'.2 heq'
        exact absurd hk_eq.symm hk'_ne
      simp only [hne_true, ↓reduceIte, hne_false]
    · simp only [hk', ↓reduceIte]

  have hj_search : ∃ b, (List.finRange n).findSome? (fj i) = some b := by
    exact List.findSome?_exists_of_mem _ _ j (diameterIncreasingSem σ i j k dir)
      (List.mem_finRange j) hfj_match

  have hj_exact : (List.finRange n).findSome? (fj i) = some (diameterIncreasingSem σ i j k dir) := by
    apply List.findSome?_unique _ _ j (diameterIncreasingSem σ i j k dir) (List.mem_finRange j) hfj_match
    intro j' _ hj'_ne
    simp only [fj]
    by_cases hij' : i < j'
    · rw [dif_pos hij']
      rw [List.findSome?_all_none]
      intro k' _
      simp only [fk]
      by_cases hk' : k' ≠ i ∧ k' ≠ j'
      · rw [if_pos hk']
        have hne_true : idx ≠ auxOffset + diameterIncreasingIndex n i j' k' hij' true := by
          simp only [hidx]
          intro heq
          have heq' : diameterIncreasingIndex n i j k hij dir = diameterIncreasingIndex n i j' k' hij' true := by omega
          have ⟨_, hj_eq, _, _⟩ := diameterIncreasingIndex_injective hn3 hki hkj hk'.1 hk'.2 heq'
          exact absurd hj_eq.symm hj'_ne
        have hne_false : idx ≠ auxOffset + diameterIncreasingIndex n i j' k' hij' false := by
          simp only [hidx]
          intro heq
          have heq' : diameterIncreasingIndex n i j k hij dir = diameterIncreasingIndex n i j' k' hij' false := by omega
          have ⟨_, hj_eq, _, _⟩ := diameterIncreasingIndex_injective hn3 hki hkj hk'.1 hk'.2 heq'
          exact absurd hj_eq.symm hj'_ne
        simp only [hne_true, ↓reduceIte, hne_false]
      · simp only [hk', ↓reduceIte]
    · simp only [hij', ↓reduceDIte]

  have hi_exact : (List.finRange n).findSome? fi = some (diameterIncreasingSem σ i j k dir) := by
    have hfi_val : fi i = some (diameterIncreasingSem σ i j k dir) := by
      simp only [fi, hj_exact]
    apply List.findSome?_unique _ _ i (diameterIncreasingSem σ i j k dir) (List.mem_finRange i) hfi_val
    intro i' _ hi'_ne
    simp only [fi]
    rw [List.findSome?_all_none]
    intro j' _
    simp only [fj]
    by_cases hij' : i' < j'
    · rw [dif_pos hij']
      rw [List.findSome?_all_none]
      intro k' _
      simp only [fk]
      by_cases hk' : k' ≠ i' ∧ k' ≠ j'
      · rw [if_pos hk']
        have hne_true : idx ≠ auxOffset + diameterIncreasingIndex n i' j' k' hij' true := by
          simp only [hidx]
          intro heq
          have heq' : diameterIncreasingIndex n i j k hij dir = diameterIncreasingIndex n i' j' k' hij' true := by omega
          have ⟨hi_eq, _, _, _⟩ := diameterIncreasingIndex_injective hn3 hki hkj hk'.1 hk'.2 heq'
          exact absurd hi_eq.symm hi'_ne
        have hne_false : idx ≠ auxOffset + diameterIncreasingIndex n i' j' k' hij' false := by
          simp only [hidx]
          intro heq
          have heq' : diameterIncreasingIndex n i j k hij dir = diameterIncreasingIndex n i' j' k' hij' false := by omega
          have ⟨hi_eq, _, _, _⟩ := diameterIncreasingIndex_injective hn3 hki hkj hk'.1 hk'.2 heq'
          exact absurd hi_eq.symm hi'_ne
        simp only [hne_true, ↓reduceIte, hne_false]
      · simp only [hk', ↓reduceIte]
    · simp only [hij', ↓reduceDIte]

  rw [hi_exact]

/-- nonBipartiteWitnessIndex is always >= nonBipartiteWitnessStart n -/
lemma nonBipartiteWitnessIndex_ge_nonBipartiteWitnessStart {n : Nat} (u v : Fin n)
    (huv : u < v) (hu0 : 0 < u.val) :
    nonBipartiteWitnessIndex n u v huv hu0 ≥ nonBipartiteWitnessStart n := by
  unfold nonBipartiteWitnessIndex
  exact Nat.le_add_right _ _

/-- diameterIncreasingIndex is always < nonBipartiteWitnessStart n -/
lemma diameterIncreasingIndex_lt_nonBipartiteWitnessStart {n : Nat} (i j k : Fin n)
    (hij : i < j) (hki : k ≠ i) (hkj : k ≠ j) (dir : Bool) :
    diameterIncreasingIndex n i j k hij dir < nonBipartiteWitnessStart n := by
  have hpair := pairIdx_lt_pairCount i j hij
  have hkidx := kIdx_lt_n_minus_2 i j k hij hki hkj
  have hn : n ≥ 2 := by have := i.isLt; have := j.isLt; omega
  unfold diameterIncreasingIndex nonBipartiteWitnessStart diameterIncreasingStart pairCount tripleCount
  simp only
  let pairIdx := i.val * (2 * n - i.val - 1) / 2 + (j.val - i.val - 1)
  let stride := 2 * (n - 2)
  let kIdx := if k.val < i.val then k.val else if k.val < j.val then k.val - 1 else k.val - 2
  let dirOffset := if dir = true then 0 else n - 2
  have hdirOffset_bound : dirOffset ≤ n - 2 := by simp only [dirOffset]; cases dir <;> simp
  have hkIdx_bound : kIdx < n - 2 := hkidx
  have hdir_kIdx_bound : dirOffset + kIdx < stride := by simp only [dirOffset, stride] at *; omega
  have hpair_succ : pairIdx + 1 ≤ n * (n - 1) / 2 := by
    have : pairIdx < n * (n - 1) / 2 := hpair
    omega
  have h1 : pairIdx * stride + (dirOffset + kIdx) < (pairIdx + 1) * stride := by
    have heq : (pairIdx + 1) * stride = pairIdx * stride + stride := by ring
    omega
  have h2 : (pairIdx + 1) * stride ≤ (n * (n - 1) / 2) * stride := by
    exact Nat.mul_le_mul_right stride hpair_succ
  have hbound : pairIdx * stride + dirOffset + kIdx < n * (n - 1) / 2 * stride := by
    calc pairIdx * stride + dirOffset + kIdx
        = pairIdx * stride + (dirOffset + kIdx) := by ring
      _ < (pairIdx + 1) * stride := h1
      _ ≤ n * (n - 1) / 2 * stride := h2
  simp only [pairIdx, stride, kIdx, dirOffset] at hbound ⊢
  omega

/-- nonBipartiteWitnessIndex is injective -/
lemma nonBipartiteWitnessIndex_injective {n : Nat} {u v u' v' : Fin n}
    {huv : u < v} {huv' : u' < v'} {hu0 : 0 < u.val} {hu0' : 0 < u'.val}
    (heq : nonBipartiteWitnessIndex n u v huv hu0 = nonBipartiteWitnessIndex n u' v' huv' hu0') :
    u = u' ∧ v = v' := by
  unfold nonBipartiteWitnessIndex at heq
  have heq' : (u.val - 1) * (2 * (n - 1) - (u.val - 1) - 1) / 2 + (v.val - u.val - 1) =
              (u'.val - 1) * (2 * (n - 1) - (u'.val - 1) - 1) / 2 + (v'.val - u'.val - 1) := by
    exact Nat.add_left_cancel heq
  have hu : u.val < n := u.isLt
  have hv : v.val < n := v.isLt
  have hu' : u'.val < n := u'.isLt
  have hv' : v'.val < n := v'.isLt
  have huv_val : u.val < v.val := huv
  have huv'_val : u'.val < v'.val := huv'
  by_cases huu : u = u'
  · subst huu
    have hcancel : v.val - u.val - 1 = v'.val - u.val - 1 := Nat.add_left_cancel heq'
    have hv_eq_val : v.val = v'.val := by omega
    exact ⟨rfl, Fin.ext hv_eq_val⟩
  · -- u ≠ u', derive contradiction using triangular index structure
    exfalso
    have huu_val : u.val ≠ u'.val := fun h => huu (Fin.ext h)
    let uVal := u.val - 1
    let uVal' := u'.val - 1
    have hn3 : n ≥ 3 := by
      omega
    rcases Nat.lt_or_gt_of_ne huu_val with hlt | hgt
    · -- u < u' case
      have h_lhs_bound : (u.val - 1) * (2 * (n - 1) - (u.val - 1) - 1) / 2 + (v.val - u.val - 1) ≤
                         (u.val - 1) * (2 * (n - 1) - (u.val - 1) - 1) / 2 + (n - u.val - 2) := by
        apply Nat.add_le_add_left
        omega
      have h_rhs_bound : (u'.val - 1) * (2 * (n - 1) - (u'.val - 1) - 1) / 2 ≤
                         (u'.val - 1) * (2 * (n - 1) - (u'.val - 1) - 1) / 2 + (v'.val - u'.val - 1) := by
        omega
      have hn_bound : (u.val - 1) + 2 ≤ n - 1 := by omega
      have h_gap : (u.val - 1) * (2 * (n - 1) - (u.val - 1) - 1) / 2 + (n - 1 - (u.val - 1) - 2) <
                   ((u.val - 1) + 1) * (2 * (n - 1) - ((u.val - 1) + 1) - 1) / 2 := by
        have key := pairIdx_range_disjoint (n - 1) (u.val - 1) hn_bound
        convert key using 2
      have h_mono : u.val * (2 * (n - 1) - u.val - 1) / 2 ≤
                    (u'.val - 1) * (2 * (n - 1) - (u'.val - 1) - 1) / 2 := by
        have hab : u.val ≤ u'.val - 1 := by omega
        have hbn : (u'.val - 1) + 1 ≤ n - 1 := by omega
        exact pairIdx_base_mono (n - 1) u.val (u'.val - 1) hab hbn
      have h_final : (u.val - 1) * (2 * (n - 1) - (u.val - 1) - 1) / 2 + (v.val - u.val - 1) <
                     (u'.val - 1) * (2 * (n - 1) - (u'.val - 1) - 1) / 2 + (v'.val - u'.val - 1) := by
        calc (u.val - 1) * (2 * (n - 1) - (u.val - 1) - 1) / 2 + (v.val - u.val - 1)
            ≤ (u.val - 1) * (2 * (n - 1) - (u.val - 1) - 1) / 2 + (n - u.val - 2) := h_lhs_bound
          _ = (u.val - 1) * (2 * (n - 1) - (u.val - 1) - 1) / 2 + (n - 1 - (u.val - 1) - 2) := by omega
          _ < ((u.val - 1) + 1) * (2 * (n - 1) - ((u.val - 1) + 1) - 1) / 2 := h_gap
          _ = u.val * (2 * (n - 1) - u.val - 1) / 2 := by
                have hsub : u.val - 1 + 1 = u.val := Nat.sub_add_cancel hu0
                simp only [hsub]
          _ ≤ (u'.val - 1) * (2 * (n - 1) - (u'.val - 1) - 1) / 2 := h_mono
          _ ≤ (u'.val - 1) * (2 * (n - 1) - (u'.val - 1) - 1) / 2 + (v'.val - u'.val - 1) := h_rhs_bound
      exact absurd heq' (Nat.ne_of_lt h_final)
    · -- u > u' case (symmetric)
      have h_lhs_bound : (u'.val - 1) * (2 * (n - 1) - (u'.val - 1) - 1) / 2 + (v'.val - u'.val - 1) ≤
                         (u'.val - 1) * (2 * (n - 1) - (u'.val - 1) - 1) / 2 + (n - u'.val - 2) := by
        apply Nat.add_le_add_left
        omega
      have h_rhs_bound : (u.val - 1) * (2 * (n - 1) - (u.val - 1) - 1) / 2 ≤
                         (u.val - 1) * (2 * (n - 1) - (u.val - 1) - 1) / 2 + (v.val - u.val - 1) := by
        omega
      have hn_bound : (u'.val - 1) + 2 ≤ n - 1 := by omega
      have h_gap : (u'.val - 1) * (2 * (n - 1) - (u'.val - 1) - 1) / 2 + (n - 1 - (u'.val - 1) - 2) <
                   ((u'.val - 1) + 1) * (2 * (n - 1) - ((u'.val - 1) + 1) - 1) / 2 := by
        have key := pairIdx_range_disjoint (n - 1) (u'.val - 1) hn_bound
        convert key using 2
      have h_mono : u'.val * (2 * (n - 1) - u'.val - 1) / 2 ≤
                    (u.val - 1) * (2 * (n - 1) - (u.val - 1) - 1) / 2 := by
        have hab : u'.val ≤ u.val - 1 := by omega
        have hbn : (u.val - 1) + 1 ≤ n - 1 := by omega
        exact pairIdx_base_mono (n - 1) u'.val (u.val - 1) hab hbn
      have h_final : (u'.val - 1) * (2 * (n - 1) - (u'.val - 1) - 1) / 2 + (v'.val - u'.val - 1) <
                     (u.val - 1) * (2 * (n - 1) - (u.val - 1) - 1) / 2 + (v.val - u.val - 1) := by
        calc (u'.val - 1) * (2 * (n - 1) - (u'.val - 1) - 1) / 2 + (v'.val - u'.val - 1)
            ≤ (u'.val - 1) * (2 * (n - 1) - (u'.val - 1) - 1) / 2 + (n - u'.val - 2) := h_lhs_bound
          _ = (u'.val - 1) * (2 * (n - 1) - (u'.val - 1) - 1) / 2 + (n - 1 - (u'.val - 1) - 2) := by omega
          _ < ((u'.val - 1) + 1) * (2 * (n - 1) - ((u'.val - 1) + 1) - 1) / 2 := h_gap
          _ = u'.val * (2 * (n - 1) - u'.val - 1) / 2 := by
                have hsub : u'.val - 1 + 1 = u'.val := Nat.sub_add_cancel hu0'
                simp only [hsub]
          _ ≤ (u.val - 1) * (2 * (n - 1) - (u.val - 1) - 1) / 2 := h_mono
          _ ≤ (u.val - 1) * (2 * (n - 1) - (u.val - 1) - 1) / 2 + (v.val - u.val - 1) := h_rhs_bound
      exact absurd heq'.symm (Nat.ne_of_lt h_final)

/-- nonBipartiteWitnessIndex is always < firstNeighborhoodWitnessStart n -/
lemma nonBipartiteWitnessIndex_lt_firstNeighborhoodWitnessStart {n : Nat} (hn : n > 2)
    (u v : Fin n) (huv : u < v) (hu0 : 0 < u.val) :
    nonBipartiteWitnessIndex n u v huv hu0 < firstNeighborhoodWitnessStart n := by
  unfold nonBipartiteWitnessIndex firstNeighborhoodWitnessStart
  apply Nat.add_lt_add_left
  exact nonBipartitePairIdx_lt_witnessCount hn u v huv hu0

/-- firstNeighborhoodWitnessIndex is always >= firstNeighborhoodWitnessStart n -/
lemma firstNeighborhoodWitnessIndex_ge_firstNeighborhoodWitnessStart {n : Nat} (x y : Fin n)
    (hxy : x < y) (hx0 : 0 < x.val) :
    firstNeighborhoodWitnessIndex n x y hxy hx0 ≥ firstNeighborhoodWitnessStart n := by
  unfold firstNeighborhoodWitnessIndex
  exact Nat.le_add_right _ _

/-- firstNeighborhoodWitnessIndex is injective (same formula as nonBipartiteWitnessIndex) -/
lemma firstNeighborhoodWitnessIndex_injective {n : Nat} {x y x' y' : Fin n}
    {hxy : x < y} {hxy' : x' < y'} {hx0 : 0 < x.val} {hx0' : 0 < x'.val}
    (heq : firstNeighborhoodWitnessIndex n x y hxy hx0 = firstNeighborhoodWitnessIndex n x' y' hxy' hx0') :
    x = x' ∧ y = y' := by
  unfold firstNeighborhoodWitnessIndex at heq
  have heq' : (x.val - 1) * (2 * (n - 1) - (x.val - 1) - 1) / 2 + (y.val - x.val - 1) =
              (x'.val - 1) * (2 * (n - 1) - (x'.val - 1) - 1) / 2 + (y'.val - x'.val - 1) := by
    exact Nat.add_left_cancel heq
  have hx : x.val < n := x.isLt
  have hy : y.val < n := y.isLt
  have hx' : x'.val < n := x'.isLt
  have hy' : y'.val < n := y'.isLt
  have hxy_val : x.val < y.val := hxy
  have hxy'_val : x'.val < y'.val := hxy'
  by_cases hxx : x = x'
  · subst hxx
    have hcancel : y.val - x.val - 1 = y'.val - x.val - 1 := Nat.add_left_cancel heq'
    have hy_eq_val : y.val = y'.val := by omega
    exact ⟨rfl, Fin.ext hy_eq_val⟩
  · -- x ≠ x', derive contradiction using triangular index structure
    exfalso
    have hxx_val : x.val ≠ x'.val := fun h => hxx (Fin.ext h)
    have hn3 : n ≥ 3 := by omega
    rcases Nat.lt_or_gt_of_ne hxx_val with hlt | hgt
    · -- x < x' case
      have h_lhs_bound : (x.val - 1) * (2 * (n - 1) - (x.val - 1) - 1) / 2 + (y.val - x.val - 1) ≤
                         (x.val - 1) * (2 * (n - 1) - (x.val - 1) - 1) / 2 + (n - x.val - 2) := by
        apply Nat.add_le_add_left; omega
      have h_rhs_bound : (x'.val - 1) * (2 * (n - 1) - (x'.val - 1) - 1) / 2 ≤
                         (x'.val - 1) * (2 * (n - 1) - (x'.val - 1) - 1) / 2 + (y'.val - x'.val - 1) := by omega
      have hn_bound : (x.val - 1) + 2 ≤ n - 1 := by omega
      have h_gap : (x.val - 1) * (2 * (n - 1) - (x.val - 1) - 1) / 2 + (n - 1 - (x.val - 1) - 2) <
                   ((x.val - 1) + 1) * (2 * (n - 1) - ((x.val - 1) + 1) - 1) / 2 := by
        have key := pairIdx_range_disjoint (n - 1) (x.val - 1) hn_bound
        convert key using 2
      have h_mono : x.val * (2 * (n - 1) - x.val - 1) / 2 ≤
                    (x'.val - 1) * (2 * (n - 1) - (x'.val - 1) - 1) / 2 := by
        have hab : x.val ≤ x'.val - 1 := by omega
        have hbn : (x'.val - 1) + 1 ≤ n - 1 := by omega
        exact pairIdx_base_mono (n - 1) x.val (x'.val - 1) hab hbn
      have h_final : (x.val - 1) * (2 * (n - 1) - (x.val - 1) - 1) / 2 + (y.val - x.val - 1) <
                     (x'.val - 1) * (2 * (n - 1) - (x'.val - 1) - 1) / 2 + (y'.val - x'.val - 1) := by
        calc (x.val - 1) * (2 * (n - 1) - (x.val - 1) - 1) / 2 + (y.val - x.val - 1)
            ≤ (x.val - 1) * (2 * (n - 1) - (x.val - 1) - 1) / 2 + (n - x.val - 2) := h_lhs_bound
          _ = (x.val - 1) * (2 * (n - 1) - (x.val - 1) - 1) / 2 + (n - 1 - (x.val - 1) - 2) := by omega
          _ < ((x.val - 1) + 1) * (2 * (n - 1) - ((x.val - 1) + 1) - 1) / 2 := h_gap
          _ = x.val * (2 * (n - 1) - x.val - 1) / 2 := by
                have hsub : x.val - 1 + 1 = x.val := Nat.sub_add_cancel hx0
                simp only [hsub]
          _ ≤ (x'.val - 1) * (2 * (n - 1) - (x'.val - 1) - 1) / 2 := h_mono
          _ ≤ (x'.val - 1) * (2 * (n - 1) - (x'.val - 1) - 1) / 2 + (y'.val - x'.val - 1) := h_rhs_bound
      exact absurd heq' (Nat.ne_of_lt h_final)
    · -- x > x' case (symmetric)
      have h_lhs_bound : (x'.val - 1) * (2 * (n - 1) - (x'.val - 1) - 1) / 2 + (y'.val - x'.val - 1) ≤
                         (x'.val - 1) * (2 * (n - 1) - (x'.val - 1) - 1) / 2 + (n - x'.val - 2) := by
        apply Nat.add_le_add_left; omega
      have h_rhs_bound : (x.val - 1) * (2 * (n - 1) - (x.val - 1) - 1) / 2 ≤
                         (x.val - 1) * (2 * (n - 1) - (x.val - 1) - 1) / 2 + (y.val - x.val - 1) := by omega
      have hn_bound : (x'.val - 1) + 2 ≤ n - 1 := by omega
      have h_gap : (x'.val - 1) * (2 * (n - 1) - (x'.val - 1) - 1) / 2 + (n - 1 - (x'.val - 1) - 2) <
                   ((x'.val - 1) + 1) * (2 * (n - 1) - ((x'.val - 1) + 1) - 1) / 2 := by
        have key := pairIdx_range_disjoint (n - 1) (x'.val - 1) hn_bound
        convert key using 2
      have h_mono : x'.val * (2 * (n - 1) - x'.val - 1) / 2 ≤
                    (x.val - 1) * (2 * (n - 1) - (x.val - 1) - 1) / 2 := by
        have hab : x'.val ≤ x.val - 1 := by omega
        have hbn : (x.val - 1) + 1 ≤ n - 1 := by omega
        exact pairIdx_base_mono (n - 1) x'.val (x.val - 1) hab hbn
      have h_final : (x'.val - 1) * (2 * (n - 1) - (x'.val - 1) - 1) / 2 + (y'.val - x'.val - 1) <
                     (x.val - 1) * (2 * (n - 1) - (x.val - 1) - 1) / 2 + (y.val - x.val - 1) := by
        calc (x'.val - 1) * (2 * (n - 1) - (x'.val - 1) - 1) / 2 + (y'.val - x'.val - 1)
            ≤ (x'.val - 1) * (2 * (n - 1) - (x'.val - 1) - 1) / 2 + (n - x'.val - 2) := h_lhs_bound
          _ = (x'.val - 1) * (2 * (n - 1) - (x'.val - 1) - 1) / 2 + (n - 1 - (x'.val - 1) - 2) := by omega
          _ < ((x'.val - 1) + 1) * (2 * (n - 1) - ((x'.val - 1) + 1) - 1) / 2 := h_gap
          _ = x'.val * (2 * (n - 1) - x'.val - 1) / 2 := by
                have hsub : x'.val - 1 + 1 = x'.val := Nat.sub_add_cancel hx0'
                simp only [hsub]
          _ ≤ (x.val - 1) * (2 * (n - 1) - (x.val - 1) - 1) / 2 := h_mono
          _ ≤ (x.val - 1) * (2 * (n - 1) - (x.val - 1) - 1) / 2 + (y.val - x.val - 1) := h_rhs_bound
      exact absurd heq'.symm (Nat.ne_of_lt h_final)

/-- Key lemma: the semantic witness returns the correct value for nonBipartiteWitness indices -/
lemma semanticMSWitness_nbw (n : Nat) (σ : Assignment n) (auxOffset : Nat)
    (u v : Fin n) (huv : u < v) (hu0 : 0 < u.val) :
    semanticMSWitness n σ auxOffset (.aux (auxOffset + nonBipartiteWitnessIndex n u v huv hu0)) =
    nonBipartiteWitnessSem σ u v hu0 := by
  have hge : ¬(auxOffset + nonBipartiteWitnessIndex n u v huv hu0 < auxOffset) := by omega
  unfold semanticMSWitness
  simp only [hge, ↓reduceIte]

  set idx := auxOffset + nonBipartiteWitnessIndex n u v huv hu0 with hidx

  have hnbw_ge := nonBipartiteWitnessIndex_ge_nonBipartiteWitnessStart u v huv hu0

  have hcn_none : (List.finRange n).findSome? (fun i' =>
      (List.finRange n).findSome? (fun j' =>
        if hij' : i' < j' then
          (List.finRange n).findSome? (fun k' =>
            if hk' : k' ≠ i' ∧ k' ≠ j' then
              if idx = auxOffset + commonNeighborIndex n i' j' k' hij'
              then some (commonNeighborSem σ i' j' k')
              else none
            else none)
        else none)) = none := by
    rw [List.findSome?_all_none]
    intro i' _
    rw [List.findSome?_all_none]
    intro j' _
    by_cases hij' : i' < j'
    · simp only [hij', ↓reduceDIte]
      rw [List.findSome?_all_none]
      intro k' _
      by_cases hk' : k' ≠ i' ∧ k' ≠ j'
      · rw [dif_pos hk']
        have hcn_lt := commonNeighborIndex_lt_tripleCount i' j' k' hij' hk'.1 hk'.2
        have hne : idx ≠ auxOffset + commonNeighborIndex n i' j' k' hij' := by
          simp only [hidx]
          unfold nonBipartiteWitnessStart diameterIncreasingStart at hnbw_ge
          omega
        simp only [hne, ↓reduceIte]
      · simp only [hk', dite_false]
    · simp only [hij', ↓reduceDIte]

  simp only [hcn_none]

  have hncn_none : (List.finRange n).findSome? (fun i' =>
      (List.finRange n).findSome? (fun j' =>
        if hij' : i' < j' then
          if idx = auxOffset + noCommonNeighborIndex n i' j' hij'
          then some (noCommonNeighborSem σ i' j')
          else none
        else none)) = none := by
    rw [List.findSome?_all_none]
    intro i' _
    rw [List.findSome?_all_none]
    intro j' _
    by_cases hij' : i' < j'
    · simp only [hij', ↓reduceDIte]
      have hncn_lt := noCommonNeighborIndex_lt_diameterIncreasingStart i' j' hij'
      have hne : idx ≠ auxOffset + noCommonNeighborIndex n i' j' hij' := by
        simp only [hidx]
        unfold nonBipartiteWitnessStart at hnbw_ge
        omega
      simp only [hne, ↓reduceIte]
    · simp only [hij', ↓reduceDIte]

  simp only [hncn_none]

  have hdi_none : (List.finRange n).findSome? (fun i' =>
      (List.finRange n).findSome? (fun j' =>
        if hij' : i' < j' then
          (List.finRange n).findSome? (fun k' =>
            if k' ≠ i' ∧ k' ≠ j' then
              if idx = auxOffset + diameterIncreasingIndex n i' j' k' hij' true
              then some (diameterIncreasingSem σ i' j' k' true)
              else if idx = auxOffset + diameterIncreasingIndex n i' j' k' hij' false
              then some (diameterIncreasingSem σ i' j' k' false)
              else none
            else none)
        else none)) = none := by
    rw [List.findSome?_all_none]
    intro i' _
    rw [List.findSome?_all_none]
    intro j' _
    by_cases hij' : i' < j'
    · simp only [hij', ↓reduceDIte]
      rw [List.findSome?_all_none]
      intro k' _
      by_cases hk' : k' ≠ i' ∧ k' ≠ j'
      · rw [if_pos hk']
        have hdi_lt_true := diameterIncreasingIndex_lt_nonBipartiteWitnessStart i' j' k' hij' hk'.1 hk'.2 true
        have hdi_lt_false := diameterIncreasingIndex_lt_nonBipartiteWitnessStart i' j' k' hij' hk'.1 hk'.2 false
        have hne_true : idx ≠ auxOffset + diameterIncreasingIndex n i' j' k' hij' true := by
          simp only [hidx]; omega
        have hne_false : idx ≠ auxOffset + diameterIncreasingIndex n i' j' k' hij' false := by
          simp only [hidx]; omega
        simp only [hne_true, ↓reduceIte, hne_false]
      · simp only [hk', ↓reduceIte]
    · simp only [hij', ↓reduceDIte]

  simp only [hdi_none]

  let fv (u' : Fin n) := fun v' =>
    if huv' : u' < v' then
      if hu0' : 0 < u'.val then
        if idx = auxOffset + nonBipartiteWitnessIndex n u' v' huv' hu0'
        then some (nonBipartiteWitnessSem σ u' v' hu0')
        else none
      else none
    else none

  let fu := fun u' => (List.finRange n).findSome? (fv u')

  have hfv_match : fv u v = some (nonBipartiteWitnessSem σ u v hu0) := by
    simp only [fv]
    rw [dif_pos huv, dif_pos hu0]
    simp only [hidx, ↓reduceIte]

  have hv_search : ∃ b, (List.finRange n).findSome? (fv u) = some b := by
    exact List.findSome?_exists_of_mem _ _ v (nonBipartiteWitnessSem σ u v hu0)
      (List.mem_finRange v) hfv_match

  have hv_exact : (List.finRange n).findSome? (fv u) = some (nonBipartiteWitnessSem σ u v hu0) := by
    apply List.findSome?_unique _ _ v (nonBipartiteWitnessSem σ u v hu0) (List.mem_finRange v) hfv_match
    intro v' _ hv'_ne
    simp only [fv]
    by_cases huv' : u < v'
    · rw [dif_pos huv']
      rw [dif_pos hu0]
      have hne : idx ≠ auxOffset + nonBipartiteWitnessIndex n u v' huv' hu0 := by
        simp only [hidx]
        intro heq
        have heq' : nonBipartiteWitnessIndex n u v huv hu0 = nonBipartiteWitnessIndex n u v' huv' hu0 := by omega
        have ⟨_, hv_eq⟩ := nonBipartiteWitnessIndex_injective heq'
        exact absurd hv_eq.symm hv'_ne
      simp only [hne, ↓reduceIte]
    · simp only [huv', ↓reduceDIte]

  have hu_search : ∃ b, (List.finRange n).findSome? fu = some b := by
    obtain ⟨b, hb⟩ := hv_search
    exact List.findSome?_exists_of_mem _ _ u b (List.mem_finRange u) hb

  have hu_exact : (List.finRange n).findSome? fu = some (nonBipartiteWitnessSem σ u v hu0) := by
    have hfu_val : fu u = some (nonBipartiteWitnessSem σ u v hu0) := by
      simp only [fu, hv_exact]
    apply List.findSome?_unique _ _ u (nonBipartiteWitnessSem σ u v hu0) (List.mem_finRange u) hfu_val
    intro u' _ hu'_ne
    simp only [fu]
    rw [List.findSome?_all_none]
    intro v' _
    simp only [fv]
    by_cases huv' : u' < v'
    · rw [dif_pos huv']
      by_cases hu0' : 0 < u'.val
      · rw [dif_pos hu0']
        have hne : idx ≠ auxOffset + nonBipartiteWitnessIndex n u' v' huv' hu0' := by
          simp only [hidx]
          intro heq
          have heq' : nonBipartiteWitnessIndex n u v huv hu0 = nonBipartiteWitnessIndex n u' v' huv' hu0' := by omega
          have ⟨hu_eq, _⟩ := nonBipartiteWitnessIndex_injective heq'
          exact absurd hu_eq.symm hu'_ne
        simp only [hne, ↓reduceIte]
      · simp only [hu0', ↓reduceDIte]
    · simp only [huv', ↓reduceDIte]

  rw [hu_exact]

/-- Key lemma: the semantic witness returns the correct value for firstNeighborhoodWitness indices -/
lemma semanticMSWitness_fnw (n : Nat) (σ : Assignment n) (auxOffset : Nat)
    (x y : Fin n) (hxy : x < y) (hx0 : 0 < x.val) :
    semanticMSWitness n σ auxOffset (.aux (auxOffset + firstNeighborhoodWitnessIndex n x y hxy hx0)) =
    firstNeighborhoodWitnessSem σ x y hx0 := by
  have hge : ¬(auxOffset + firstNeighborhoodWitnessIndex n x y hxy hx0 < auxOffset) := by omega
  unfold semanticMSWitness
  simp only [hge, ↓reduceIte]

  set idx := auxOffset + firstNeighborhoodWitnessIndex n x y hxy hx0 with hidx

  have hfnw_ge := firstNeighborhoodWitnessIndex_ge_firstNeighborhoodWitnessStart x y hxy hx0

  have hcn_none : (List.finRange n).findSome? (fun i' =>
      (List.finRange n).findSome? (fun j' =>
        if hij' : i' < j' then
          (List.finRange n).findSome? (fun k' =>
            if hk' : k' ≠ i' ∧ k' ≠ j' then
              if idx = auxOffset + commonNeighborIndex n i' j' k' hij'
              then some (commonNeighborSem σ i' j' k')
              else none
            else none)
        else none)) = none := by
    rw [List.findSome?_all_none]
    intro i' _
    rw [List.findSome?_all_none]
    intro j' _
    by_cases hij' : i' < j'
    · simp only [hij', ↓reduceDIte]
      rw [List.findSome?_all_none]
      intro k' _
      by_cases hk' : k' ≠ i' ∧ k' ≠ j'
      · rw [dif_pos hk']
        have hcn_lt := commonNeighborIndex_lt_tripleCount i' j' k' hij' hk'.1 hk'.2
        have hne : idx ≠ auxOffset + commonNeighborIndex n i' j' k' hij' := by
          simp only [hidx]
          unfold firstNeighborhoodWitnessStart nonBipartiteWitnessStart diameterIncreasingStart at hfnw_ge
          omega
        simp only [hne, ↓reduceIte]
      · simp only [hk', dite_false]
    · simp only [hij', ↓reduceDIte]

  simp only [hcn_none]

  have hncn_none : (List.finRange n).findSome? (fun i' =>
      (List.finRange n).findSome? (fun j' =>
        if hij' : i' < j' then
          if idx = auxOffset + noCommonNeighborIndex n i' j' hij'
          then some (noCommonNeighborSem σ i' j')
          else none
        else none)) = none := by
    rw [List.findSome?_all_none]
    intro i' _
    rw [List.findSome?_all_none]
    intro j' _
    by_cases hij' : i' < j'
    · simp only [hij', ↓reduceDIte]
      have hncn_lt := noCommonNeighborIndex_lt_diameterIncreasingStart i' j' hij'
      have hne : idx ≠ auxOffset + noCommonNeighborIndex n i' j' hij' := by
        simp only [hidx]
        unfold firstNeighborhoodWitnessStart nonBipartiteWitnessStart at hfnw_ge
        omega
      simp only [hne, ↓reduceIte]
    · simp only [hij', ↓reduceDIte]

  simp only [hncn_none]

  have hdi_none : (List.finRange n).findSome? (fun i' =>
      (List.finRange n).findSome? (fun j' =>
        if hij' : i' < j' then
          (List.finRange n).findSome? (fun k' =>
            if k' ≠ i' ∧ k' ≠ j' then
              if idx = auxOffset + diameterIncreasingIndex n i' j' k' hij' true
              then some (diameterIncreasingSem σ i' j' k' true)
              else if idx = auxOffset + diameterIncreasingIndex n i' j' k' hij' false
              then some (diameterIncreasingSem σ i' j' k' false)
              else none
            else none)
        else none)) = none := by
    rw [List.findSome?_all_none]
    intro i' _
    rw [List.findSome?_all_none]
    intro j' _
    by_cases hij' : i' < j'
    · simp only [hij', ↓reduceDIte]
      rw [List.findSome?_all_none]
      intro k' _
      by_cases hk' : k' ≠ i' ∧ k' ≠ j'
      · rw [if_pos hk']
        have hdi_lt_true := diameterIncreasingIndex_lt_nonBipartiteWitnessStart i' j' k' hij' hk'.1 hk'.2 true
        have hdi_lt_false := diameterIncreasingIndex_lt_nonBipartiteWitnessStart i' j' k' hij' hk'.1 hk'.2 false
        have hnbw_le_fnw : nonBipartiteWitnessStart n ≤ firstNeighborhoodWitnessStart n := by
          unfold firstNeighborhoodWitnessStart; exact Nat.le_add_right _ _
        have hdi_lt_fnw_true := Nat.lt_of_lt_of_le hdi_lt_true hnbw_le_fnw
        have hdi_lt_fnw_false := Nat.lt_of_lt_of_le hdi_lt_false hnbw_le_fnw
        have hne_true : idx ≠ auxOffset + diameterIncreasingIndex n i' j' k' hij' true := by
          simp only [hidx]; omega
        have hne_false : idx ≠ auxOffset + diameterIncreasingIndex n i' j' k' hij' false := by
          simp only [hidx]; omega
        simp only [hne_true, ↓reduceIte, hne_false]
      · simp only [hk', ↓reduceIte]
    · simp only [hij', ↓reduceDIte]

  simp only [hdi_none]

  have hnbw_none : (List.finRange n).findSome? (fun u =>
      (List.finRange n).findSome? (fun v =>
        if huv : u < v then
          if hu0 : 0 < u.val then
            if idx = auxOffset + nonBipartiteWitnessIndex n u v huv hu0
            then some (nonBipartiteWitnessSem σ u v hu0)
            else none
          else none
        else none)) = none := by
    rw [List.findSome?_all_none]
    intro u _
    rw [List.findSome?_all_none]
    intro v _
    by_cases huv : u < v
    · simp only [huv, ↓reduceDIte]
      by_cases hu0 : 0 < u.val
      · rw [dif_pos hu0]
        have hn3 : n > 2 := by
          have hx_ge_1 : x.val ≥ 1 := hx0
          have hy_gt_x : y.val > x.val := hxy
          have hy_lt_n : y.val < n := y.isLt
          omega
        have hnbw_lt := nonBipartiteWitnessIndex_lt_firstNeighborhoodWitnessStart hn3 u v huv hu0
        have hne : idx ≠ auxOffset + nonBipartiteWitnessIndex n u v huv hu0 := by
          simp only [hidx]; omega
        simp only [hne, ↓reduceIte]
      · simp only [hu0, ↓reduceDIte]
    · simp only [huv, ↓reduceDIte]

  simp only [hnbw_none]

  let fv (x' : Fin n) := fun y' =>
    if hxy' : x' < y' then
      if hx0' : 0 < x'.val then
        if idx = auxOffset + firstNeighborhoodWitnessIndex n x' y' hxy' hx0'
        then some (firstNeighborhoodWitnessSem σ x' y' hx0')
        else none
      else none
    else none

  let fu := fun x' => (List.finRange n).findSome? (fv x')

  have hfv_match : fv x y = some (firstNeighborhoodWitnessSem σ x y hx0) := by
    simp only [fv]
    rw [dif_pos hxy, dif_pos hx0]
    simp only [hidx, ↓reduceIte]

  have hy_search : ∃ b, (List.finRange n).findSome? (fv x) = some b := by
    exact List.findSome?_exists_of_mem _ _ y (firstNeighborhoodWitnessSem σ x y hx0)
      (List.mem_finRange y) hfv_match

  have hy_exact : (List.finRange n).findSome? (fv x) = some (firstNeighborhoodWitnessSem σ x y hx0) := by
    apply List.findSome?_unique _ _ y (firstNeighborhoodWitnessSem σ x y hx0) (List.mem_finRange y) hfv_match
    intro y' _ hy'_ne
    simp only [fv]
    by_cases hxy' : x < y'
    · rw [dif_pos hxy']
      rw [dif_pos hx0]
      have hne : idx ≠ auxOffset + firstNeighborhoodWitnessIndex n x y' hxy' hx0 := by
        simp only [hidx]
        intro heq
        have heq' : firstNeighborhoodWitnessIndex n x y hxy hx0 = firstNeighborhoodWitnessIndex n x y' hxy' hx0 := by omega
        have ⟨_, hy_eq⟩ := firstNeighborhoodWitnessIndex_injective heq'
        exact absurd hy_eq.symm hy'_ne
      simp only [hne, ↓reduceIte]
    · simp only [hxy', ↓reduceDIte]

  have hx_search : ∃ b, (List.finRange n).findSome? fu = some b := by
    obtain ⟨b, hb⟩ := hy_search
    exact List.findSome?_exists_of_mem _ _ x b (List.mem_finRange x) hb

  have hx_exact : (List.finRange n).findSome? fu = some (firstNeighborhoodWitnessSem σ x y hx0) := by
    have hfu_val : fu x = some (firstNeighborhoodWitnessSem σ x y hx0) := by
      simp only [fu, hy_exact]
    apply List.findSome?_unique _ _ x (firstNeighborhoodWitnessSem σ x y hx0) (List.mem_finRange x) hfu_val
    intro x' _ hx'_ne
    simp only [fu]
    rw [List.findSome?_all_none]
    intro y' _
    simp only [fv]
    by_cases hxy' : x' < y'
    · rw [dif_pos hxy']
      by_cases hx0' : 0 < x'.val
      · rw [dif_pos hx0']
        have hne : idx ≠ auxOffset + firstNeighborhoodWitnessIndex n x' y' hxy' hx0' := by
          simp only [hidx]
          intro heq
          have heq' : firstNeighborhoodWitnessIndex n x y hxy hx0 = firstNeighborhoodWitnessIndex n x' y' hxy' hx0' := by omega
          have ⟨hx_eq, _⟩ := firstNeighborhoodWitnessIndex_injective heq'
          exact absurd hx_eq.symm hx'_ne
        simp only [hne, ↓reduceIte]
      · simp only [hx0', ↓reduceDIte]
    · simp only [hxy', ↓reduceDIte]

  rw [hx_exact]

/-! ### Combined D2C + NonBipartite completeness -/

/-- The combined D2C and NonBipartite encoding is satisfied by the semantic witness -/
lemma encodeD2C_NonBip_complete {n : Nat} (σ : Assignment n) (auxOffset : Nat)
    (hn : 2 < n)
    (hD2C : IsDiameter2Critical (PropGraph.fromAssignment σ).toSimpleGraph)
    (hNonBip : HasNonBipartiteWitness (PropGraph.fromAssignment σ).toSimpleGraph ⟨0, Nat.lt_trans Nat.zero_lt_two hn⟩) :
    ∃ σ',
      (∀ i j (h : i < j), σ' (.edge i j h) = σ (.edge i j h)) ∧
      (∀ idx, idx < auxOffset → σ' (.aux idx) = false) ∧
      CNF.eval σ' (encodeDiameter2Critical n auxOffset) = true ∧
      CNF.eval σ' (encodeNonBipartite n auxOffset) = true := by
  use semanticMSWitness n σ auxOffset
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Agreement on edges
    exact fun i j h => semanticMSWitness_edge n σ auxOffset i j h
  · -- Low aux vars are false
    exact fun idx hidx => semanticMSWitness_aux_low n σ auxOffset idx hidx
  · -- D2C clauses satisfied
    apply encodeDiameter2Critical_complete σ auxOffset hD2C
    · exact fun a b h => semanticMSWitness_edge n σ auxOffset a b h
    · exact fun i j k hij hki hkj => semanticMSWitness_cn n σ auxOffset i j k hij hki hkj
    · exact fun i j hij => semanticMSWitness_ncn n σ auxOffset i j hij
    · exact fun i j k hij dir hki hkj => semanticMSWitness_di n σ auxOffset i j k hij dir hki hkj
  · -- NonBipartite clauses satisfied
    apply encodeNonBipartite_complete σ auxOffset hn hNonBip
    · exact fun a b h => semanticMSWitness_edge n σ auxOffset a b h
    · exact fun u v huv hu0 => semanticMSWitness_nbw n σ auxOffset u v huv hu0
    · exact fun x y hxy hx0 => semanticMSWitness_fnw n σ auxOffset x y hxy hx0

/-- Combined D2C and NonBipartite completeness with first neighborhood witness -/
lemma encodeD2C_NonBip_complete_firstNeighborhood {n : Nat} (σ : Assignment n) (auxOffset : Nat)
    (hn : 2 < n)
    (hD2C : IsDiameter2Critical (PropGraph.fromAssignment σ).toSimpleGraph)
    (hFirstNeighborhood : HasFirstNeighborhoodWitness (PropGraph.fromAssignment σ).toSimpleGraph
                          ⟨0, Nat.lt_trans Nat.zero_lt_two hn⟩) :
    ∃ σ',
      (∀ i j (h : i < j), σ' (.edge i j h) = σ (.edge i j h)) ∧
      (∀ idx, idx < auxOffset → σ' (.aux idx) = false) ∧
      CNF.eval σ' (encodeDiameter2Critical n auxOffset) = true ∧
      CNF.eval σ' (encodeNonBipartite n auxOffset) = true := by
  use semanticMSWitness n σ auxOffset
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Agreement on edges
    exact fun i j h => semanticMSWitness_edge n σ auxOffset i j h
  · -- Low aux vars are false
    exact fun idx hidx => semanticMSWitness_aux_low n σ auxOffset idx hidx
  · -- D2C clauses satisfied
    apply encodeDiameter2Critical_complete σ auxOffset hD2C
    · exact fun a b h => semanticMSWitness_edge n σ auxOffset a b h
    · exact fun i j k hij hki hkj => semanticMSWitness_cn n σ auxOffset i j k hij hki hkj
    · exact fun i j hij => semanticMSWitness_ncn n σ auxOffset i j hij
    · exact fun i j k hij dir hki hkj => semanticMSWitness_di n σ auxOffset i j k hij dir hki hkj
  · -- NonBipartite clauses satisfied (using first neighborhood version)
    apply encodeNonBipartite_complete_firstNeighborhood σ auxOffset hn hFirstNeighborhood
    · exact fun a b h => semanticMSWitness_edge n σ auxOffset a b h
    · exact fun u v huv hu0 => semanticMSWitness_nbw n σ auxOffset u v huv hu0
    · exact fun x y hxy hx0 => semanticMSWitness_fnw n σ auxOffset x y hxy hx0

/-! ## Main Completeness Theorems -/

/-- Completeness for the second neighborhood case.
    If G has an edge in the second neighborhood of vertex 0, the encoding is satisfied. -/
lemma encodeMurtySimon_complete_secondNeighborhood {n : Nat} (hn : 2 < n) (σ : Assignment n)
    (hD2C : IsDiameter2Critical (PropGraph.fromAssignment σ).toSimpleGraph)
    (hN2Wit : HasNonBipartiteWitness (PropGraph.fromAssignment σ).toSimpleGraph
              ⟨0, Nat.lt_trans Nat.zero_lt_two hn⟩)
    (hEdges : edgeCount (PropGraph.fromAssignment σ).toSimpleGraph ≥ n * n / 4) :
    ∃ σ', Assignment.agreeOnEdges σ' σ ∧ CNF.eval σ' (encodeMurtySimon n).1 = true := by
  set auxOffset := PropVar.edgeVarCount n with hauxOffset
  set counterAuxOffset := auxOffset + murtySimonAuxCount n with hcounterAuxOffset

  obtain ⟨σ_ms, hMS_edge, hMS_low, hMS_d2c, hMS_nonbip⟩ :=
    encodeD2C_NonBip_complete σ auxOffset hn hD2C hN2Wit

  obtain ⟨σ_counter, hCounter_edge, hCounter_low, hCounter_sat⟩ :=
    encodeMinEdges_complete σ (n * n / 4) counterAuxOffset hEdges

  use combineWitnesses σ_ms σ_counter counterAuxOffset
  constructor
  · -- Agree on edges
    intro i j h
    simp only [combineWitnesses]
    exact hMS_edge i j h
  · -- CNF satisfaction
    simp only [encodeMurtySimon, show ¬(n ≤ 2) from by omega, ↓reduceIte]
    rw [CNF_eval_append', CNF_eval_append']
    simp only [Bool.and_eq_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · -- D2C clauses satisfied
      have hD2C_agree : CNF.eval (combineWitnesses σ_ms σ_counter counterAuxOffset)
                          (encodeDiameter2Critical n auxOffset) =
                        CNF.eval σ_ms (encodeDiameter2Critical n auxOffset) := by
        apply CNF_eval_eq_of_agree_on_vars
        intro v hv
        match v with
        | .edge i j h =>
          simp only [combineWitnesses]
        | .aux idx =>
          have hrange := encodeDiameter2Critical_aux_range hn auxOffset (.aux idx) hv
          simp only at hrange
          have hidx_lt : idx < counterAuxOffset := by
            rw [hcounterAuxOffset]
            exact hrange.2
          simp only [combineWitnesses, hidx_lt, ↓reduceIte]
      rw [hD2C_agree, hMS_d2c]
    · -- Non-bipartite clauses satisfied
      have hNonBip_agree : CNF.eval (combineWitnesses σ_ms σ_counter counterAuxOffset)
                             (encodeNonBipartite n auxOffset) =
                           CNF.eval σ_ms (encodeNonBipartite n auxOffset) := by
        apply CNF_eval_eq_of_agree_on_vars
        intro v hv
        match v with
        | .edge i j h =>
          simp only [combineWitnesses]
        | .aux idx =>
          have hrange := encodeNonBipartite_aux_range auxOffset (.aux idx) hv
          simp only at hrange
          have hidx_lt : idx < counterAuxOffset := by
            rw [hcounterAuxOffset]
            exact hrange.2
          simp only [combineWitnesses, hidx_lt, ↓reduceIte]
      rw [hNonBip_agree, hMS_nonbip]
    · -- Edge count clauses satisfied
      have hEdge_agree : CNF.eval (combineWitnesses σ_ms σ_counter counterAuxOffset)
                           (encodeMinEdges n (n * n / 4) counterAuxOffset).1 =
                         CNF.eval σ_counter (encodeMinEdges n (n * n / 4) counterAuxOffset).1 := by
        apply CNF_eval_eq_of_agree_on_vars
        intro v hv
        match v with
        | .edge i j h =>
          simp only [combineWitnesses, hMS_edge, hCounter_edge]
        | .aux idx =>
          have hrange := encodeMinEdges_aux_range (n * n / 4) counterAuxOffset (.aux idx) hv
          simp only at hrange
          have hidx_ge : ¬(idx < counterAuxOffset) := Nat.not_lt.mpr hrange
          simp only [combineWitnesses, hidx_ge, ↓reduceIte]
      rw [hEdge_agree, hCounter_sat]

/-- Convert non-ordered first neighborhood witness to ordered for vertex 0.
    Valid because x,y are both adjacent to 0, so 0 < x and 0 < y (since G is loopless).
    We can always reorder so x < y. -/
lemma firstNeighborhood_witness_to_ordered {n : Nat} (hn : 2 < n)
    (G : SimpleGraph (Fin n))
    (h : Constraint.HasFirstNeighborhoodWitness G ⟨0, Nat.lt_trans Nat.zero_lt_two hn⟩) :
    HasFirstNeighborhoodWitness G ⟨0, Nat.lt_trans Nat.zero_lt_two hn⟩ := by
  obtain ⟨x, y, hne, hadj0x, hadj0y, hadjxy⟩ := h
  have hx0 : x ≠ ⟨0, Nat.lt_trans Nat.zero_lt_two hn⟩ := by
    intro heq
    rw [heq] at hadj0x
    exact G.loopless _ hadj0x
  have hy0 : y ≠ ⟨0, Nat.lt_trans Nat.zero_lt_two hn⟩ := by
    intro heq
    rw [heq] at hadj0y
    exact G.loopless _ hadj0y
  have hx_pos : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx0 (Fin.ext h))
  have hy_pos : 0 < y.val := Nat.pos_of_ne_zero (fun h => hy0 (Fin.ext h))
  by_cases hlt : x < y
  · exact ⟨x, y, hx_pos, hlt, hadj0x, hadj0y, hadjxy⟩
  · -- x ≥ y, and since x ≠ y, we have y < x
    have hyx : y < x := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h => hne (Fin.ext h.symm))
    exact ⟨y, x, hy_pos, hyx, hadj0y, hadj0x, G.symm hadjxy⟩

/-- Completeness for the first neighborhood case.
    If G has an edge in the first neighborhood of vertex 0 (triangle through 0),
    the encoding is satisfied.

    Note: Uses the non-ordered witness from Constraint (matching the bridge theorem output). -/
lemma encodeMurtySimon_complete_firstNeighborhood {n : Nat} (hn : 2 < n) (σ : Assignment n)
    (hD2C : IsDiameter2Critical (PropGraph.fromAssignment σ).toSimpleGraph)
    (hN1Wit : Constraint.HasFirstNeighborhoodWitness (PropGraph.fromAssignment σ).toSimpleGraph
              ⟨0, Nat.lt_trans Nat.zero_lt_two hn⟩)
    (hEdges : edgeCount (PropGraph.fromAssignment σ).toSimpleGraph ≥ n * n / 4) :
    ∃ σ', Assignment.agreeOnEdges σ' σ ∧ CNF.eval σ' (encodeMurtySimon n).1 = true := by
  have hN1Ord := firstNeighborhood_witness_to_ordered hn _ hN1Wit

  set auxOffset := PropVar.edgeVarCount n with hauxOffset
  set counterAuxOffset := auxOffset + murtySimonAuxCount n with hcounterAuxOffset

  obtain ⟨σ_ms, hMS_edge, hMS_low, hMS_d2c, hMS_nonbip⟩ :=
    encodeD2C_NonBip_complete_firstNeighborhood σ auxOffset hn hD2C hN1Ord

  obtain ⟨σ_counter, hCounter_edge, hCounter_low, hCounter_sat⟩ :=
    encodeMinEdges_complete σ (n * n / 4) counterAuxOffset hEdges

  use combineWitnesses σ_ms σ_counter counterAuxOffset
  constructor
  · -- Agree on edges
    intro i j h
    simp only [combineWitnesses]
    exact hMS_edge i j h
  · -- CNF satisfaction
    simp only [encodeMurtySimon, show ¬(n ≤ 2) from by omega, ↓reduceIte]
    rw [CNF_eval_append', CNF_eval_append']
    simp only [Bool.and_eq_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · -- D2C clauses satisfied
      have hD2C_agree : CNF.eval (combineWitnesses σ_ms σ_counter counterAuxOffset)
                          (encodeDiameter2Critical n auxOffset) =
                        CNF.eval σ_ms (encodeDiameter2Critical n auxOffset) := by
        apply CNF_eval_eq_of_agree_on_vars
        intro v hv
        match v with
        | .edge i j h =>
          simp only [combineWitnesses]
        | .aux idx =>
          have hrange := encodeDiameter2Critical_aux_range hn auxOffset (.aux idx) hv
          simp only at hrange
          have hidx_lt : idx < counterAuxOffset := by
            rw [hcounterAuxOffset]
            exact hrange.2
          simp only [combineWitnesses, hidx_lt, ↓reduceIte]
      rw [hD2C_agree, hMS_d2c]
    · -- Non-bipartite clauses satisfied
      have hNonBip_agree : CNF.eval (combineWitnesses σ_ms σ_counter counterAuxOffset)
                             (encodeNonBipartite n auxOffset) =
                           CNF.eval σ_ms (encodeNonBipartite n auxOffset) := by
        apply CNF_eval_eq_of_agree_on_vars
        intro v hv
        match v with
        | .edge i j h =>
          simp only [combineWitnesses]
        | .aux idx =>
          have hrange := encodeNonBipartite_aux_range auxOffset (.aux idx) hv
          simp only at hrange
          have hidx_lt : idx < counterAuxOffset := by
            rw [hcounterAuxOffset]
            exact hrange.2
          simp only [combineWitnesses, hidx_lt, ↓reduceIte]
      rw [hNonBip_agree, hMS_nonbip]
    · -- Edge count clauses satisfied
      have hEdge_agree : CNF.eval (combineWitnesses σ_ms σ_counter counterAuxOffset)
                           (encodeMinEdges n (n * n / 4) counterAuxOffset).1 =
                         CNF.eval σ_counter (encodeMinEdges n (n * n / 4) counterAuxOffset).1 := by
        apply CNF_eval_eq_of_agree_on_vars
        intro v hv
        match v with
        | .edge i j h =>
          simp only [combineWitnesses, hMS_edge, hCounter_edge]
        | .aux idx =>
          have hrange := encodeMinEdges_aux_range (n * n / 4) counterAuxOffset (.aux idx) hv
          simp only at hrange
          have hidx_ge : ¬(idx < counterAuxOffset) := Nat.not_lt.mpr hrange
          simp only [combineWitnesses, hidx_ge, ↓reduceIte]
      rw [hEdge_agree, hCounter_sat]

/-- Convert non-ordered second neighborhood witness to ordered for vertex 0.
    Valid because u,w ≠ 0 (they're non-adjacent to 0 but adjacent to each other),
    and we can always reorder so u < w. -/
lemma secondNeighborhood_witness_to_ordered {n : Nat} (hn : 2 < n)
    (G : SimpleGraph (Fin n))
    (h : Constraint.HasNonBipartiteWitness G ⟨0, Nat.lt_trans Nat.zero_lt_two hn⟩) :
    HasNonBipartiteWitness G ⟨0, Nat.lt_trans Nat.zero_lt_two hn⟩ := by
  obtain ⟨u, w, hne, hnu, hnw, hadj⟩ := h
  have hu0 : u ≠ ⟨0, Nat.lt_trans Nat.zero_lt_two hn⟩ := by
    intro heq
    rw [heq] at hadj
    exact hnw hadj
  have hw0 : w ≠ ⟨0, Nat.lt_trans Nat.zero_lt_two hn⟩ := by
    intro heq
    rw [heq] at hadj
    exact hnu (G.symm hadj)
  have hu_pos : 0 < u.val := Nat.pos_of_ne_zero (fun h => hu0 (Fin.ext h))
  have hw_pos : 0 < w.val := Nat.pos_of_ne_zero (fun h => hw0 (Fin.ext h))
  by_cases hlt : u < w
  · exact ⟨u, w, hu_pos, hlt, hnu, hnw, hadj⟩
  · -- u ≥ w, and since u ≠ w, we have w < u
    have hwu : w < u := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h => hne (Fin.ext h.symm))
    exact ⟨w, u, hw_pos, hwu, hnw, hnu, G.symm hadj⟩

/-- Main completeness theorem for Murty-Simon encoding with proper bipartiteness.

    If a graph G is:
    1. Diameter-2-critical
    2. Non-bipartite (properly defined as not 2-colorable)
    3. Has at least ⌊n²/4⌋ edges

    Then there exists an assignment σ' that:
    - Agrees with σ on edge variables
    - Satisfies the complete Murty-Simon CNF encoding -/
theorem encodeMurtySimon_complete {n : Nat} (hn : 2 < n) (σ : Assignment n)
    (hD2C : IsDiameter2Critical (PropGraph.fromAssignment σ).toSimpleGraph)
    (hNonBip : Constraint.IsNonBipartite (PropGraph.fromAssignment σ).toSimpleGraph)
    (hEdges : edgeCount (PropGraph.fromAssignment σ).toSimpleGraph ≥ n * n / 4) :
    ∃ σ', Assignment.agreeOnEdges σ' σ ∧ CNF.eval σ' (encodeMurtySimon n).1 = true := by
  let v0 : Fin n := ⟨0, Nat.lt_trans Nat.zero_lt_two hn⟩
  have hWit := Constraint.nonBipartite_diameter2_witness_exists _ hD2C.1 hNonBip v0
  rcases hWit with hN1 | hN2
  · -- First neighborhood case: triangle through vertex 0
    exact encodeMurtySimon_complete_firstNeighborhood hn σ hD2C hN1 hEdges
  · -- Second neighborhood case: edge in second neighborhood
    have hN2Ord := secondNeighborhood_witness_to_ordered hn _ hN2
    exact encodeMurtySimon_complete_secondNeighborhood hn σ hD2C hN2Ord hEdges

end LeanSMS.Encode
