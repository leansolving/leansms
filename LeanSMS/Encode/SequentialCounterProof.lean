/-
  LeanSMS - Sequential Counter Correctness Proofs
  Soundness and completeness for the "at most k" encoding
-/

import LeanSMS.Encode.SequentialCounter
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Use

namespace LeanSMS.Encode

open LeanSMS

/-! ## Semantic Definitions

The sequential counter uses auxiliary variables with the following semantic meaning:
  counterVars[i][j] = true  iff  at least j+1 of {x₀,...,xᵢ} are true

We define functions to compute this semantic value from a list of boolean values.
-/

/-- Count of true values in first (i+1) elements of xs -/
def countTruePrefix (xs : List Bool) (i : Nat) : Nat :=
  (xs.take (i + 1)).countP id

/-- Semantic meaning of counter variable s[i,j]:
    "at least j+1 of the first i+1 inputs are true" -/
def counterSem (xs : List Bool) (i j : Nat) : Bool :=
  countTruePrefix xs i ≥ j + 1

/-- The total count of true values -/
def countTrue (xs : List Bool) : Nat :=
  xs.countP id

/-! ## Soundness Proof

If the CNF produced by encodeAtMostK is satisfied, then at most k inputs are true.

Key insight: The overflow clauses ensure that if k+1 inputs are true, the CNF is unsatisfied.
-/

/-! ### Helper lemmas for CNF evaluation -/

lemma CNF.eval_append {α : Type} [DecidableEq α] (σ : α → Bool) (c1 c2 : CNF α) :
    CNF.eval σ (c1 ++ c2) = (CNF.eval σ c1 && CNF.eval σ c2) := by
  simp only [CNF.eval, List.all_append]

lemma CNF.eval_append_left {α : Type} [DecidableEq α] (σ : α → Bool) (c1 c2 : CNF α)
    (h : CNF.eval σ (c1 ++ c2) = true) : CNF.eval σ c1 = true := by
  rw [CNF.eval_append, Bool.and_eq_true] at h
  exact h.1

lemma CNF.eval_append_right {α : Type} [DecidableEq α] (σ : α → Bool) (c1 c2 : CNF α)
    (h : CNF.eval σ (c1 ++ c2) = true) : CNF.eval σ c2 = true := by
  rw [CNF.eval_append, Bool.and_eq_true] at h
  exact h.2

/-! ### Counter variable semantics

We define what it means for counter variables to correctly track the count.
-/

/-- The counter variable getter function (extracted for clarity) -/
def getCounterVar (n : Nat) (vars : Array (PropVar n)) (k auxOffset : Nat)
    (row col : Nat) : PropVar n :=
  if row = 0 then
    if col = 0 then vars[0]!
    else PropVar.aux (auxOffset + col - 1)
  else
    PropVar.aux (auxOffset + (k - 1) + (row - 1) * k + col)

/-- getCounterVar and getCounterVarAux are identical -/
lemma getCounterVar_eq_getCounterVarAux (n : Nat) (vars : Array (PropVar n)) (k auxOffset row col : Nat) :
    getCounterVar n vars k auxOffset row col = getCounterVarAux n vars k auxOffset row col := rfl

/-- Invariant: s[i,j] = true implies at least j+1 of x₀..xᵢ are true

This invariant is established by the init and transfer clauses.
The soundness proof relies on this invariant being maintained. -/
def counterInvariant (σ : Assignment n) (xs : List Bool) (k auxOffset : Nat)
    (vars : Array (PropVar n)) (i j : Nat) : Prop :=
  σ (getCounterVar n vars k auxOffset i j) = true →
  countTruePrefix xs i ≥ j + 1

/-! ### Main soundness argument

The proof proceeds by showing:
1. The counter invariant holds for all (i, j) with j < k
2. The overflow clauses prevent having k+1 true variables

The full proof requires establishing the counter invariant by induction on the
clauses. For the main theorem, we use the key property that the overflow
clauses prevent more than k variables from being true.
-/

/-- Helper: if there are more than n true values, there exists an index i
    such that exactly n true values precede position i, and xs[i] = true.
    This finds the (n+1)-th true value. -/
lemma exists_index_with_count (xs : List Bool) (n : Nat) (h : n < xs.countP id) :
    ∃ i, i < xs.length ∧ (xs.take i).countP id = n ∧ xs[i]? = some true := by
  induction xs generalizing n with
  | nil =>
    simp at h
  | cons x xs' ih =>
    simp only [List.countP_cons] at h
    cases hx : x with
    | false =>
      simp only [hx, id_eq] at h
      obtain ⟨i', hi'_bound, hi'_count, hi'_true⟩ := ih n h
      refine ⟨i' + 1, ?_, ?_, ?_⟩
      · simp only [List.length_cons]; omega
      · -- (xs.take (i'+1)).countP id = ((false :: xs').take (i'+1)).countP id
        rw [List.take_cons (by omega : 0 < i' + 1)]
        simp only [Nat.add_sub_cancel, List.countP_cons, id_eq, hi'_count]
        exact rfl
      · -- xs[i'+1]? = xs'[i']?
        simp only [List.getElem?_cons_succ, hi'_true]
    | true =>
      simp only [hx, id_eq, ↓reduceIte] at h
      cases n with
      | zero =>
        refine ⟨0, ?_, ?_, ?_⟩
        · simp only [List.length_cons]; omega
        · simp only [List.take_zero, List.countP_nil]
        · simp only [List.getElem?_cons_zero]
      | succ n' =>
        have h' : n' < xs'.countP id := by omega
        obtain ⟨i', hi'_bound, hi'_count, hi'_true⟩ := ih n' h'
        refine ⟨i' + 1, ?_, ?_, ?_⟩
        · simp only [List.length_cons]; omega
        · -- ((true :: xs').take (i'+1)).countP id = n' + 1
          rw [List.take_cons (by omega : 0 < i' + 1)]
          simp only [Nat.add_sub_cancel, List.countP_cons, id_eq, ↓reduceIte, hi'_count]
        · simp only [List.getElem?_cons_succ, hi'_true]

/-- Key invariant: if for each position i where x_{i+1} is true,
the count of true values in x₀..xᵢ is less than k, then total count ≤ k.

This captures the key property enforced by overflow clauses. -/
lemma overflow_property_implies_count_le (xs : List Bool) (k : Nat) (hk : k > 0) :
    (∀ i, i + 1 < xs.length → xs[i + 1]? = some true → countTruePrefix xs i < k) →
    xs.countP id ≤ k := by
  intro h_overflow
  by_contra h_gt
  have h_lt : k < xs.countP id := Nat.lt_of_not_le h_gt
  obtain ⟨i, hi_bound, hi_count, hi_true⟩ := exists_index_with_count xs k h_lt
  have hi_pos : i > 0 := by
    by_contra h_not_pos
    have hi_zero : i = 0 := Nat.eq_zero_of_not_pos h_not_pos
    rw [hi_zero] at hi_count
    simp only [List.take_zero, List.countP_nil] at hi_count
    omega
  have hj := h_overflow (i - 1) (by omega) (by simp only [Nat.sub_add_cancel hi_pos]; exact hi_true)
  unfold countTruePrefix at hj
  simp only [Nat.sub_add_cancel hi_pos] at hj
  omega

/-! ### Helper lemmas for clause extraction

These lemmas extract specific clauses from the sequential counter encoding
and derive their implications when the CNF is satisfied.
-/

/-- The init clause ¬s[0,j] (for j > 0) is in the CNF -/
lemma init_clause_mem (n : Nat) (vars : Array (PropVar n)) (k auxOffset : Nat)
    (hk : k > 1) (hvars : vars.size > 0)
    (j : Nat) (hj : j > 0) (hjk : j < k) :
    [Literal.neg (PropVar.aux (auxOffset + j - 1))] ∈ seqCounterClausesAux n vars k auxOffset := by
  unfold seqCounterClausesAux seqCounterBaseClauses
  have hk' : k ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.lt_trans Nat.one_pos hk)
  have hvars' : vars.size ≠ 0 := Nat.pos_iff_ne_zero.mp hvars
  simp only [hvars', hk', or_self, ↓reduceIte]
  apply List.mem_append_left
  apply List.mem_append_left
  rw [List.mem_map]
  refine ⟨j - 1, ?_, ?_⟩
  · rw [List.mem_range]
    omega
  · simp only [Nat.sub_add_cancel hj]

/-- Init clauses force s[0,j] = false for j > 0 -/
lemma init_clause_forces_false (σ : Assignment n) (vars : Array (PropVar n))
    (k auxOffset : Nat) (hk : k > 1) (hvars : vars.size > 0)
    (hsat : CNF.eval σ (seqCounterClausesAux n vars k auxOffset) = true)
    (j : Nat) (hj : j > 0) (hjk : j < k) :
    σ (getCounterVar n vars k auxOffset 0 j) = false := by
  unfold getCounterVar
  simp only [↓reduceIte, Nat.pos_iff_ne_zero.mp hj]
  have hclause_mem := init_clause_mem n vars k auxOffset hk hvars j hj hjk
  rw [CNF.eval] at hsat
  have hclause_sat := List.all_eq_true.mp hsat _ hclause_mem
  simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false] at hclause_sat
  simp only [Literal.eval, Literal.neg] at hclause_sat
  exact beq_iff_eq.mp hclause_sat

/-- The transfer clause ¬x_{i+1} ∨ s[i+1,0] is in the CNF -/
lemma transfer_clause_c1_mem (n : Nat) (vars : Array (PropVar n)) (k auxOffset : Nat)
    (hk : k > 0) (hvars : vars.size > 0)
    (i : Nat) (hi : i + 1 < vars.size) :
    [Literal.neg vars[i + 1]!, Literal.pos (getCounterVar n vars k auxOffset (i + 1) 0)]
    ∈ seqCounterClausesAux n vars k auxOffset := by
  unfold seqCounterClausesAux seqCounterBaseClauses getCounterVar getCounterVarAux
  have hk' : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk
  have hvars' : vars.size ≠ 0 := Nat.pos_iff_ne_zero.mp hvars
  simp only [hvars', hk', or_self, ↓reduceIte]
  apply List.mem_append_left
  apply List.mem_append_right
  rw [List.mem_flatMap]
  refine ⟨i, ?_, ?_⟩
  · rw [List.mem_range]; omega
  · -- The structure is [[c1]] ++ flatMap...
    apply List.mem_append_left
    simp only [List.mem_singleton, Nat.add_sub_cancel, Nat.add_zero]

/-- Transfer clause c1: if x_{i+1} = true, then s[i+1,0] = true -/
lemma transfer_clause_c1_implies (σ : Assignment n) (vars : Array (PropVar n))
    (k auxOffset : Nat) (hk : k > 0) (hvars : vars.size > 0)
    (hsat : CNF.eval σ (seqCounterClausesAux n vars k auxOffset) = true)
    (i : Nat) (hi : i + 1 < vars.size) :
    σ vars[i + 1]! = true → σ (getCounterVar n vars k auxOffset (i + 1) 0) = true := by
  intro hx_true
  have hclause_mem := transfer_clause_c1_mem n vars k auxOffset hk hvars i hi
  rw [CNF.eval] at hsat
  have hclause_sat := List.all_eq_true.mp hsat _ hclause_mem
  simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
             Literal.eval, Literal.neg, Literal.pos] at hclause_sat
  rw [hx_true] at hclause_sat
  simp at hclause_sat
  exact hclause_sat

/-- The monotonicity clause ¬s[i,j] ∨ s[i+1,j] is in the CNF -/
lemma monotonicity_clause_mem (n : Nat) (vars : Array (PropVar n)) (k auxOffset : Nat)
    (hk : k > 0) (hvars : vars.size > 0)
    (i j : Nat) (hi : i + 1 < vars.size) (hj : j < k) :
    [Literal.neg (getCounterVar n vars k auxOffset i j),
     Literal.pos (getCounterVar n vars k auxOffset (i + 1) j)]
    ∈ seqCounterClausesAux n vars k auxOffset := by
  unfold seqCounterClausesAux seqCounterBaseClauses seqCounterOverflowClauses
         getCounterVar getCounterVarAux
  simp only [gt_iff_lt, Nat.pos_iff_ne_zero] at hk hvars
  simp only [hvars, hk, ↓reduceIte, or_self]
  apply List.mem_append_left
  apply List.mem_append_right
  rw [List.mem_flatMap]
  refine ⟨i, List.mem_range.mpr (Nat.lt_sub_of_add_lt hi), ?_⟩
  apply List.mem_append_right
  rw [List.mem_flatMap]
  refine ⟨j, List.mem_range.mpr hj, ?_⟩
  apply List.mem_append_left
  simp only [List.mem_cons]
  left
  trivial

/-- Monotonicity clause: if s[i,j] = true, then s[i+1,j] = true -/
lemma monotonicity_clause_implies (σ : Assignment n) (vars : Array (PropVar n))
    (k auxOffset : Nat) (hk : k > 0) (hvars : vars.size > 0)
    (hsat : CNF.eval σ (seqCounterClausesAux n vars k auxOffset) = true)
    (i j : Nat) (hi : i + 1 < vars.size) (hj : j < k) :
    σ (getCounterVar n vars k auxOffset i j) = true →
    σ (getCounterVar n vars k auxOffset (i + 1) j) = true := by
  intro hs_true
  have hclause_mem := monotonicity_clause_mem n vars k auxOffset hk hvars i j hi hj
  rw [CNF.eval] at hsat
  have hclause_sat := List.all_eq_true.mp hsat _ hclause_mem
  simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false] at hclause_sat
  unfold Literal.eval Literal.neg Literal.pos at hclause_sat
  simp only at hclause_sat
  rw [hs_true] at hclause_sat
  simp at hclause_sat
  exact hclause_sat

/-- The increment clause ¬s[i,j] ∨ ¬x_{i+1} ∨ s[i+1,j+1] is in the CNF when j < k-1 -/
lemma increment_clause_mem (n : Nat) (vars : Array (PropVar n)) (k auxOffset : Nat)
    (hk : k > 0) (hvars : vars.size > 0)
    (i j : Nat) (hi : i + 1 < vars.size) (hj : j + 1 < k) :
    [Literal.neg (getCounterVar n vars k auxOffset i j),
     Literal.neg vars[i + 1]!,
     Literal.pos (getCounterVar n vars k auxOffset (i + 1) (j + 1))]
    ∈ seqCounterClausesAux n vars k auxOffset := by
  unfold seqCounterClausesAux seqCounterBaseClauses getCounterVar getCounterVarAux
  have hk' : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk
  have hvars' : vars.size ≠ 0 := Nat.pos_iff_ne_zero.mp hvars
  simp only [hvars', hk', or_self, ↓reduceIte]
  apply List.mem_append_left
  apply List.mem_append_right
  rw [List.mem_flatMap]
  refine ⟨i, List.mem_range.mpr (Nat.lt_sub_of_add_lt hi), ?_⟩
  apply List.mem_append_right
  rw [List.mem_flatMap]
  have hj' : j < k := Nat.lt_of_succ_lt hj
  refine ⟨j, List.mem_range.mpr hj', ?_⟩
  apply List.mem_append_right
  simp
  exact Nat.lt_sub_of_add_lt hj

/-- Increment clause: if s[i,j] = true and x_{i+1} = true, then s[i+1,j+1] = true (for j < k-1) -/
lemma increment_clause_implies (σ : Assignment n) (vars : Array (PropVar n))
    (k auxOffset : Nat) (hk : k > 0) (hvars : vars.size > 0)
    (hsat : CNF.eval σ (seqCounterClausesAux n vars k auxOffset) = true)
    (i j : Nat) (hi : i + 1 < vars.size) (hj : j + 1 < k) :
    σ (getCounterVar n vars k auxOffset i j) = true →
    σ vars[i + 1]! = true →
    σ (getCounterVar n vars k auxOffset (i + 1) (j + 1)) = true := by
  intro hs_true hx_true
  have hclause_mem := increment_clause_mem n vars k auxOffset hk hvars i j hi hj
  rw [CNF.eval] at hsat
  have hclause_sat := List.all_eq_true.mp hsat _ hclause_mem
  simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false] at hclause_sat
  unfold Literal.eval Literal.neg Literal.pos at hclause_sat
  simp only at hclause_sat
  rw [hs_true, hx_true] at hclause_sat
  simp at hclause_sat
  exact hclause_sat

/-- The exactness clause s[i,j] ∨ x_{i+1} ∨ ¬s[i+1,j] is in the CNF -/
lemma exactness_clause_mem (n : Nat) (vars : Array (PropVar n)) (k auxOffset : Nat)
    (hk : k > 0) (hvars : vars.size > 0)
    (i j : Nat) (hi : i + 1 < vars.size) (hj : j < k) :
    [Literal.pos (getCounterVar n vars k auxOffset i j),
     Literal.pos vars[i + 1]!,
     Literal.neg (getCounterVar n vars k auxOffset (i + 1) j)]
    ∈ seqCounterClausesAux n vars k auxOffset := by
  unfold seqCounterClausesAux seqCounterBaseClauses getCounterVar getCounterVarAux
  have hk' : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk
  have hvars' : vars.size ≠ 0 := Nat.pos_iff_ne_zero.mp hvars
  simp only [hvars', hk', or_self, ↓reduceIte]
  apply List.mem_append_left
  apply List.mem_append_right
  rw [List.mem_flatMap]
  refine ⟨i, List.mem_range.mpr (Nat.lt_sub_of_add_lt hi), ?_⟩
  apply List.mem_append_right
  rw [List.mem_flatMap]
  refine ⟨j, List.mem_range.mpr hj, ?_⟩
  apply List.mem_append_left
  simp only [List.mem_cons]
  right
  left
  trivial

/-- Exactness clause: if s[i+1,j] = true, then s[i,j] = true OR x_{i+1} = true -/
lemma exactness_clause_implies (σ : Assignment n) (vars : Array (PropVar n))
    (k auxOffset : Nat) (hk : k > 0) (hvars : vars.size > 0)
    (hsat : CNF.eval σ (seqCounterClausesAux n vars k auxOffset) = true)
    (i j : Nat) (hi : i + 1 < vars.size) (hj : j < k) :
    σ (getCounterVar n vars k auxOffset (i + 1) j) = true →
    σ (getCounterVar n vars k auxOffset i j) = true ∨ σ vars[i + 1]! = true := by
  intro hs_curr_true
  have hclause_mem := exactness_clause_mem n vars k auxOffset hk hvars i j hi hj
  rw [CNF.eval] at hsat
  have hclause_sat := List.all_eq_true.mp hsat _ hclause_mem
  simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false] at hclause_sat
  unfold Literal.eval Literal.neg Literal.pos at hclause_sat
  simp only at hclause_sat
  rw [hs_curr_true] at hclause_sat
  simp at hclause_sat
  exact hclause_sat

/-- The bound clause s[i,j] ∨ ¬s[i+1,j+1] is in the CNF when j < k-1 -/
lemma bound_clause_mem (n : Nat) (vars : Array (PropVar n)) (k auxOffset : Nat)
    (hk : k > 0) (hvars : vars.size > 0)
    (i j : Nat) (hi : i + 1 < vars.size) (hj : j + 1 < k) :
    [Literal.pos (getCounterVar n vars k auxOffset i j),
     Literal.neg (getCounterVar n vars k auxOffset (i + 1) (j + 1))]
    ∈ seqCounterClausesAux n vars k auxOffset := by
  unfold seqCounterClausesAux seqCounterBaseClauses getCounterVar getCounterVarAux
  have hk' : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk
  have hvars' : vars.size ≠ 0 := Nat.pos_iff_ne_zero.mp hvars
  simp only [hvars', hk', or_self, ↓reduceIte]
  apply List.mem_append_left
  apply List.mem_append_right
  rw [List.mem_flatMap]
  refine ⟨i, List.mem_range.mpr (Nat.lt_sub_of_add_lt hi), ?_⟩
  apply List.mem_append_right
  rw [List.mem_flatMap]
  have hj' : j < k := Nat.lt_of_succ_lt hj
  refine ⟨j, List.mem_range.mpr hj', ?_⟩
  apply List.mem_append_right
  simp only [Nat.lt_sub_of_add_lt hj, ↓reduceIte, List.mem_cons]
  right
  left
  trivial

/-- Bound clause: if s[i+1,j+1] = true, then s[i,j] = true (for j < k-1) -/
lemma bound_clause_implies (σ : Assignment n) (vars : Array (PropVar n))
    (k auxOffset : Nat) (hk : k > 0) (hvars : vars.size > 0)
    (hsat : CNF.eval σ (seqCounterClausesAux n vars k auxOffset) = true)
    (i j : Nat) (hi : i + 1 < vars.size) (hj : j + 1 < k) :
    σ (getCounterVar n vars k auxOffset (i + 1) (j + 1)) = true →
    σ (getCounterVar n vars k auxOffset i j) = true := by
  intro hs_next_true
  have hclause_mem := bound_clause_mem n vars k auxOffset hk hvars i j hi hj
  rw [CNF.eval] at hsat
  have hclause_sat := List.all_eq_true.mp hsat _ hclause_mem
  simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false] at hclause_sat
  unfold Literal.eval Literal.neg Literal.pos at hclause_sat
  simp only at hclause_sat
  rw [hs_next_true] at hclause_sat
  simp at hclause_sat
  exact hclause_sat

/-! ### Helper lemmas for countTruePrefix -/

/-- countTruePrefix at 0 is at most 1 -/
lemma countTruePrefix_zero_le_one (xs : List Bool) : countTruePrefix xs 0 ≤ 1 := by
  unfold countTruePrefix
  cases xs with
  | nil => simp
  | cons x _ => simp only [List.take_succ_cons, List.take_zero, List.countP_cons,
                           List.countP_nil]; cases x <;> simp

/-- If countTruePrefix xs 0 ≥ 1, then xs[0]? = some true -/
lemma countTruePrefix_zero_ge_one (xs : List Bool) (h : countTruePrefix xs 0 ≥ 1) :
    xs[0]? = some true := by
  unfold countTruePrefix at h
  cases xs with
  | nil => simp at h
  | cons x xs' =>
    simp only [List.take_succ_cons, List.take_zero, List.countP_cons,
               List.countP_nil] at h
    cases hx : x with
    | false => simp [hx] at h
    | true => simp

/-- Recurrence for countTruePrefix: count at i+1 = count at i + (1 if xs[i+1] else 0) -/
lemma countTruePrefix_succ (xs : List Bool) (i : Nat) (hi : i + 1 < xs.length) :
    countTruePrefix xs (i + 1) = countTruePrefix xs i + (if xs[i + 1]! then 1 else 0) := by
  unfold countTruePrefix
  have h_take : xs.take (i + 1 + 1) = xs.take (i + 1) ++ [xs[i + 1]!] := by
    rw [List.take_succ]
    simp only [getElem!_def, List.getElem?_eq_getElem hi, Option.toList_some]
  rw [h_take, List.countP_append, List.countP_singleton]
  congr 1

/-- If vars[i+1] = false and count at i+1 ≥ j+1, then count at i ≥ j+1 -/
lemma countTruePrefix_succ_false (xs : List Bool) (i j : Nat) (hi : i + 1 < xs.length)
    (hxi : xs[i + 1]! = false) (hcount : countTruePrefix xs (i + 1) ≥ j + 1) :
    countTruePrefix xs i ≥ j + 1 := by
  rw [countTruePrefix_succ xs i hi, hxi] at hcount
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcount
  exact hcount

/-- If vars[i+1] = true and count at i+1 ≥ j+2, then count at i ≥ j+1 -/
lemma countTruePrefix_succ_true (xs : List Bool) (i j : Nat) (hi : i + 1 < xs.length)
    (hxi : xs[i + 1]! = true) (hcount : countTruePrefix xs (i + 1) ≥ j + 2) :
    countTruePrefix xs i ≥ j + 1 := by
  rw [countTruePrefix_succ xs i hi, hxi] at hcount
  simp only [↓reduceIte] at hcount
  omega

/-! ### Base clause versions for encodeAtLeastK soundness

These lemmas work with seqCounterBaseClauses (without overflow clauses). -/

/-- Init clause is in base clauses -/
lemma init_clause_mem_base (n : Nat) (vars : Array (PropVar n)) (k auxOffset : Nat)
    (hk : k > 1) (hvars : vars.size > 0)
    (j : Nat) (hj : j > 0) (hjk : j < k) :
    [Literal.neg (PropVar.aux (auxOffset + j - 1))] ∈ seqCounterBaseClauses n vars k auxOffset := by
  unfold seqCounterBaseClauses
  have hk' : k ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.lt_trans Nat.one_pos hk)
  have hvars' : vars.size ≠ 0 := Nat.pos_iff_ne_zero.mp hvars
  simp only [hvars', hk', or_self, ↓reduceIte]
  apply List.mem_append_left
  rw [List.mem_map]
  refine ⟨j - 1, ?_, ?_⟩
  · rw [List.mem_range]; omega
  · simp only [Nat.sub_add_cancel hj]

/-- Init clauses force s[0,j] = false for j > 0 (base version) -/
lemma init_clause_forces_false_base (σ : Assignment n) (vars : Array (PropVar n))
    (k auxOffset : Nat) (hk : k > 1) (hvars : vars.size > 0)
    (hsat : CNF.eval σ (seqCounterBaseClauses n vars k auxOffset) = true)
    (j : Nat) (hj : j > 0) (hjk : j < k) :
    σ (getCounterVar n vars k auxOffset 0 j) = false := by
  unfold getCounterVar
  simp only [↓reduceIte, Nat.pos_iff_ne_zero.mp hj]
  have hclause_mem := init_clause_mem_base n vars k auxOffset hk hvars j hj hjk
  rw [CNF.eval] at hsat
  have hclause_sat := List.all_eq_true.mp hsat _ hclause_mem
  simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false] at hclause_sat
  simp only [Literal.eval, Literal.neg] at hclause_sat
  exact beq_iff_eq.mp hclause_sat

/-- Exactness clause is in base clauses -/
lemma exactness_clause_mem_base (n : Nat) (vars : Array (PropVar n)) (k auxOffset : Nat)
    (hk : k > 0) (hvars : vars.size > 0)
    (i j : Nat) (hi : i + 1 < vars.size) (hj : j < k) :
    [Literal.pos (getCounterVar n vars k auxOffset i j), Literal.pos vars[i + 1]!,
     Literal.neg (getCounterVar n vars k auxOffset (i + 1) j)]
    ∈ seqCounterBaseClauses n vars k auxOffset := by
  unfold seqCounterBaseClauses getCounterVar getCounterVarAux
  have hk' : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk
  have hvars' : vars.size ≠ 0 := Nat.pos_iff_ne_zero.mp hvars
  simp only [hvars', hk', or_self, ↓reduceIte]
  apply List.mem_append_right
  rw [List.mem_flatMap]
  refine ⟨i, List.mem_range.mpr (Nat.lt_sub_of_add_lt hi), ?_⟩
  apply List.mem_append_right
  rw [List.mem_flatMap]
  refine ⟨j, List.mem_range.mpr hj, ?_⟩
  apply List.mem_append_left
  simp only [List.mem_cons]
  right; left; trivial

/-- Exactness clause implication (base version) -/
lemma exactness_clause_implies_base (σ : Assignment n) (vars : Array (PropVar n))
    (k auxOffset : Nat) (hk : k > 0) (hvars : vars.size > 0)
    (hsat : CNF.eval σ (seqCounterBaseClauses n vars k auxOffset) = true)
    (i j : Nat) (hi : i + 1 < vars.size) (hj : j < k) :
    σ (getCounterVar n vars k auxOffset (i + 1) j) = true →
    σ (getCounterVar n vars k auxOffset i j) = true ∨ σ vars[i + 1]! = true := by
  intro hs_curr_true
  have hclause_mem := exactness_clause_mem_base n vars k auxOffset hk hvars i j hi hj
  rw [CNF.eval] at hsat
  have hclause_sat := List.all_eq_true.mp hsat _ hclause_mem
  simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false] at hclause_sat
  unfold Literal.eval Literal.neg Literal.pos at hclause_sat
  simp only at hclause_sat
  rw [hs_curr_true] at hclause_sat
  simp at hclause_sat
  exact hclause_sat

/-- Bound clause is in base clauses -/
lemma bound_clause_mem_base (n : Nat) (vars : Array (PropVar n)) (k auxOffset : Nat)
    (hk : k > 0) (hvars : vars.size > 0)
    (i j : Nat) (hi : i + 1 < vars.size) (hj : j + 1 < k) :
    [Literal.pos (getCounterVar n vars k auxOffset i j),
     Literal.neg (getCounterVar n vars k auxOffset (i + 1) (j + 1))]
    ∈ seqCounterBaseClauses n vars k auxOffset := by
  unfold seqCounterBaseClauses getCounterVar getCounterVarAux
  have hk' : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk
  have hvars' : vars.size ≠ 0 := Nat.pos_iff_ne_zero.mp hvars
  simp only [hvars', hk', or_self, ↓reduceIte]
  apply List.mem_append_right
  rw [List.mem_flatMap]
  refine ⟨i, List.mem_range.mpr (Nat.lt_sub_of_add_lt hi), ?_⟩
  apply List.mem_append_right
  rw [List.mem_flatMap]
  have hj' : j < k := Nat.lt_of_succ_lt hj
  refine ⟨j, List.mem_range.mpr hj', ?_⟩
  apply List.mem_append_right
  simp only [Nat.lt_sub_of_add_lt hj, ↓reduceIte, List.mem_cons]
  right; left; trivial

/-- Bound clause implication (base version) -/
lemma bound_clause_implies_base (σ : Assignment n) (vars : Array (PropVar n))
    (k auxOffset : Nat) (hk : k > 0) (hvars : vars.size > 0)
    (hsat : CNF.eval σ (seqCounterBaseClauses n vars k auxOffset) = true)
    (i j : Nat) (hi : i + 1 < vars.size) (hj : j + 1 < k) :
    σ (getCounterVar n vars k auxOffset (i + 1) (j + 1)) = true →
    σ (getCounterVar n vars k auxOffset i j) = true := by
  intro hs_next_true
  have hclause_mem := bound_clause_mem_base n vars k auxOffset hk hvars i j hi hj
  rw [CNF.eval] at hsat
  have hclause_sat := List.all_eq_true.mp hsat _ hclause_mem
  simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false] at hclause_sat
  unfold Literal.eval Literal.neg Literal.pos at hclause_sat
  simp only at hclause_sat
  rw [hs_next_true] at hclause_sat
  simp at hclause_sat
  exact hclause_sat

/-- Counter invariant for base clauses: s[i, j] = true implies count ≥ j+1.
This version works with seqCounterBaseClauses (for encodeAtLeastK soundness). -/
lemma counter_true_implies_count_ge_base (σ : Assignment n) (vars : Array (PropVar n))
    (k auxOffset : Nat) (hsat : CNF.eval σ (seqCounterBaseClauses n vars k auxOffset) = true)
    (i j : Nat) (hi : i < vars.size) (hj : j < k) :
    σ (getCounterVar n vars k auxOffset i j) = true →
    countTruePrefix (vars.toList.map σ) i ≥ j + 1 := by
  induction i using Nat.strongRecOn generalizing j with
  | ind i ih =>
    intro hs_true
    have hk_pos : k > 0 := Nat.pos_of_ne_zero (fun h => absurd hj (h ▸ Nat.not_lt_zero j))
    have hvars_pos : vars.size > 0 := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
    let xs := vars.toList.map σ
    have hxs_len : xs.length = vars.size := by simp [xs]
    cases i with
    | zero =>
      cases j with
      | zero =>
        unfold getCounterVar at hs_true
        simp only [↓reduceIte] at hs_true
        unfold countTruePrefix
        cases hxs : xs with
        | nil =>
          have h_len : xs.length = 0 := by simp only [hxs, List.length_nil]
          rw [h_len] at hxs_len; omega
        | cons x xs' =>
          simp
          have hx_eq : x = σ vars[0]! := by
            simp only [xs] at hxs
            have h : (vars.toList.map σ)[0]? = some x := by
              simp only [hxs, List.getElem?_cons_zero]
            simp only [List.getElem?_map] at h
            rw [Array.getElem?_toList] at h
            simp only [Array.getElem?_eq_getElem hvars_pos, Option.map_some, Option.some.injEq] at h
            simp only [getElem!_def, Array.getElem?_eq_getElem hvars_pos]
            exact h.symm
          simp only [xs] at hxs
          rw [hxs, List.take_succ_cons, List.take_zero, hx_eq, hs_true]
          exact List.Mem.head _
      | succ j' =>
        exfalso
        have hk_gt_one : k > 1 := Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.zero_le j')) hj
        have hj'_pos : j' + 1 > 0 := Nat.succ_pos j'
        have hinit := init_clause_forces_false_base σ vars k auxOffset hk_gt_one hvars_pos hsat (j' + 1) hj'_pos hj
        unfold getCounterVar at hs_true hinit
        simp only [↓reduceIte] at hs_true hinit
        rw [hs_true] at hinit
        exact Bool.noConfusion hinit
    | succ i' =>
      have hi' : i' < vars.size := Nat.lt_of_succ_lt hi
      have hi'_xs : i' + 1 < xs.length := by simp [xs, hxs_len, hi]
      have hexact := exactness_clause_implies_base σ vars k auxOffset hk_pos hvars_pos hsat i' j hi hj hs_true
      cases hexact with
      | inl hs_prev =>
        have hcount_prev := ih i' (Nat.lt_succ_self i') j hi' hj hs_prev
        rw [countTruePrefix_succ xs i' hi'_xs]
        have : countTruePrefix xs i' = countTruePrefix (vars.toList.map σ) i' := rfl
        omega
      | inr hx_true =>
        cases j with
        | zero =>
          have hxi_xs : xs[i' + 1]! = true := by
            simp only [xs, getElem!_def, List.getElem?_map]
            rw [Array.getElem?_toList]
            simp only [Array.getElem?_eq_getElem hi, Option.map_some]
            simp only [getElem!_def, Array.getElem?_eq_getElem hi] at hx_true
            exact hx_true
          rw [countTruePrefix_succ xs i' hi'_xs, hxi_xs]
          simp only [↓reduceIte]; omega
        | succ j' =>
          have hj' : j' + 1 < k := hj
          have hbound := bound_clause_implies_base σ vars k auxOffset hk_pos hvars_pos hsat i' j' hi hj' hs_true
          have hcount_prev := ih i' (Nat.lt_succ_self i') j' hi' (Nat.lt_of_succ_lt hj') hbound
          have hxi_xs : xs[i' + 1]! = true := by
            simp only [xs, getElem!_def, List.getElem?_map]
            rw [Array.getElem?_toList]
            simp only [Array.getElem?_eq_getElem hi, Option.map_some]
            simp only [getElem!_def, Array.getElem?_eq_getElem hi] at hx_true
            exact hx_true
          rw [countTruePrefix_succ xs i' hi'_xs, hxi_xs]
          simp only [↓reduceIte]
          have : countTruePrefix xs i' = countTruePrefix (vars.toList.map σ) i' := rfl
          omega

/-- The reverse invariant: s[i, j] = true implies count ≥ j+1.
This is used for soundness (contrapositive gives count bounds). -/
lemma counter_true_implies_count_ge (σ : Assignment n) (vars : Array (PropVar n))
    (k auxOffset : Nat) (hsat : CNF.eval σ (seqCounterClausesAux n vars k auxOffset) = true)
    (i j : Nat) (hi : i < vars.size) (hj : j < k) :
    σ (getCounterVar n vars k auxOffset i j) = true →
    countTruePrefix (vars.toList.map σ) i ≥ j + 1 := by
  induction i using Nat.strongRecOn generalizing j with
  | ind i ih =>
    intro hs_true
    have hk_pos : k > 0 := Nat.pos_of_ne_zero (fun h => absurd hj (h ▸ Nat.not_lt_zero j))
    have hvars_pos : vars.size > 0 := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
    let xs := vars.toList.map σ
    have hxs_len : xs.length = vars.size := by simp [xs]

    cases i with
    | zero =>
      cases j with
      | zero =>
        unfold getCounterVar at hs_true
        simp only [↓reduceIte] at hs_true
        unfold countTruePrefix
        cases hxs : xs with
        | nil =>
          have h_len : xs.length = 0 := by simp only [hxs, List.length_nil]
          rw [h_len] at hxs_len
          omega
        | cons x xs' =>
          simp
          have hx_eq : x = σ vars[0]! := by
            simp only [xs] at hxs
            have h : (vars.toList.map σ)[0]? = some x := by
              simp only [hxs, List.getElem?_cons_zero]
            simp only [List.getElem?_map] at h
            rw [Array.getElem?_toList] at h
            simp only [Array.getElem?_eq_getElem hvars_pos, Option.map_some, Option.some.injEq] at h
            simp only [getElem!_def, Array.getElem?_eq_getElem hvars_pos]
            exact h.symm
          simp only [xs] at hxs
          rw [hxs, List.take_succ_cons, List.take_zero]
          rw [hx_eq, hs_true]
          exact List.Mem.head _
      | succ j' =>
        exfalso
        have hk_gt_one : k > 1 := Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.zero_le j')) hj
        have hj'_pos : j' + 1 > 0 := Nat.succ_pos j'
        have hj'k : j' + 1 < k := hj
        have hinit := init_clause_forces_false σ vars k auxOffset hk_gt_one hvars_pos hsat (j' + 1) hj'_pos hj'k
        unfold getCounterVar at hs_true hinit
        simp only [↓reduceIte] at hs_true hinit
        rw [hs_true] at hinit
        exact Bool.noConfusion hinit
    | succ i' =>
      have hi' : i' < vars.size := Nat.lt_of_succ_lt hi
      have hi'_xs : i' + 1 < xs.length := by simp [xs, hxs_len, hi]
      have hexact := exactness_clause_implies σ vars k auxOffset hk_pos hvars_pos hsat i' j hi hj hs_true
      cases hexact with
      | inl hs_prev =>
        have hcount_prev := ih i' (Nat.lt_succ_self i') j hi' hj hs_prev
        rw [countTruePrefix_succ xs i' hi'_xs]
        have : countTruePrefix xs i' = countTruePrefix (vars.toList.map σ) i' := rfl
        omega
      | inr hx_true =>
        cases j with
        | zero =>
          have hxi_xs : xs[i' + 1]! = true := by
            simp only [xs, getElem!_def, List.getElem?_map]
            rw [Array.getElem?_toList]
            simp only [Array.getElem?_eq_getElem hi, Option.map_some]
            simp only [getElem!_def, Array.getElem?_eq_getElem hi] at hx_true
            exact hx_true
          rw [countTruePrefix_succ xs i' hi'_xs, hxi_xs]
          simp only [↓reduceIte]
          omega
        | succ j' =>
          have hj' : j' < k := Nat.lt_of_succ_lt hj
          have hbound := bound_clause_implies σ vars k auxOffset hk_pos hvars_pos hsat i' j' hi hj hs_true
          have hcount_prev := ih i' (Nat.lt_succ_self i') j' hi' hj' hbound
          have hxi_xs : xs[i' + 1]! = true := by
            simp only [xs, getElem!_def, List.getElem?_map]
            rw [Array.getElem?_toList]
            simp only [Array.getElem?_eq_getElem hi, Option.map_some]
            simp only [getElem!_def, Array.getElem?_eq_getElem hi] at hx_true
            exact hx_true
          rw [countTruePrefix_succ xs i' hi'_xs, hxi_xs]
          simp only [↓reduceIte]
          have : countTruePrefix xs i' = countTruePrefix (vars.toList.map σ) i' := rfl
          omega

/-- The forward invariant: if count ≥ j+1, then s[i, j] = true (completeness direction).
This is used for both soundness and completeness.

The proof proceeds by strong induction on i, with case split on the last variable. -/
lemma count_ge_implies_counter_true (σ : Assignment n) (vars : Array (PropVar n))
    (k auxOffset : Nat) (hsat : CNF.eval σ (seqCounterClausesAux n vars k auxOffset) = true)
    (i j : Nat) (hi : i < vars.size) (hj : j < k) :
    countTruePrefix (vars.toList.map σ) i ≥ j + 1 →
    σ (getCounterVar n vars k auxOffset i j) = true := by
  induction i using Nat.strongRecOn generalizing j with
  | ind i ih =>
    intro hcount
    have hk_pos : k > 0 := Nat.pos_of_ne_zero (fun h => absurd hj (h ▸ Nat.not_lt_zero j))
    have hvars_pos : vars.size > 0 := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
    let xs := vars.toList.map σ
    have hxs_len : xs.length = vars.size := by simp [xs]

    cases i with
    | zero =>
      cases j with
      | zero =>
        unfold getCounterVar
        simp only [↓reduceIte]
        have h := countTruePrefix_zero_ge_one xs hcount
        simp only [xs, List.getElem?_map] at h
        rw [Array.getElem?_toList] at h
        simp only [Array.getElem?_eq_getElem hvars_pos, Option.map_some, Option.some.injEq] at h
        simp only [getElem!_def, Array.getElem?_eq_getElem hvars_pos]
        exact h
      | succ j' =>
        exfalso
        have h1 := countTruePrefix_zero_le_one xs
        have hcount' : countTruePrefix xs 0 ≥ j' + 2 := hcount
        omega
    | succ i' =>
      have hi' : i' < vars.size := Nat.lt_of_succ_lt hi
      have hi'_xs : i' + 1 < xs.length := by simp [xs, hxs_len, hi]
      by_cases hxi : σ vars[i' + 1]! = true
      case pos =>
        have hxi_xs : xs[i' + 1]! = true := by
          simp only [xs, getElem!_def, List.getElem?_map]
          rw [Array.getElem?_toList]
          simp only [Array.getElem?_eq_getElem hi, Option.map_some]
          simp only [getElem!_def, Array.getElem?_eq_getElem hi] at hxi
          exact hxi
        cases j with
        | zero =>
          exact transfer_clause_c1_implies σ vars k auxOffset hk_pos hvars_pos hsat i' hi hxi
        | succ j' =>
          have hcount' : countTruePrefix xs i' ≥ j' + 1 := by
            rw [countTruePrefix_succ xs i' hi'_xs, hxi_xs] at hcount
            simp only [↓reduceIte] at hcount
            omega
          have hj' : j' < k := Nat.lt_of_succ_lt hj
          have hj'_bound : j' + 1 < k := hj
          have hs_prev := ih i' (Nat.lt_succ_self i') j' hi' hj' hcount'
          exact increment_clause_implies σ vars k auxOffset hk_pos hvars_pos hsat i' j' hi hj'_bound hs_prev hxi
      case neg =>
        have hxi_false : σ vars[i' + 1]! = false := Bool.eq_false_iff.mpr hxi
        have hxi_xs_false : xs[i' + 1]! = false := by
          simp only [xs, getElem!_def, List.getElem?_map]
          rw [Array.getElem?_toList]
          simp only [Array.getElem?_eq_getElem hi, Option.map_some]
          simp only [getElem!_def, Array.getElem?_eq_getElem hi] at hxi_false
          exact hxi_false
        have hcount' : countTruePrefix xs i' ≥ j + 1 :=
          countTruePrefix_succ_false xs i' j hi'_xs hxi_xs_false hcount
        have hs_prev := ih i' (Nat.lt_succ_self i') j hi' hj hcount'
        exact monotonicity_clause_implies σ vars k auxOffset hk_pos hvars_pos hsat i' j hi hj hs_prev

/-- The overflow clause for index i -/
def overflowClause (n : Nat) (vars : Array (PropVar n)) (k auxOffset : Nat) (i : Nat) :
    Clause (PropVar n) :=
  [Literal.neg (getCounterVar n vars k auxOffset i (k - 1)),
   Literal.neg vars[i + 1]!]

/-- Overflow clause is in seqCounterClausesAux when i < vars.size - 1 -/
lemma overflow_clause_mem (n : Nat) (vars : Array (PropVar n)) (k auxOffset : Nat)
    (hk : k > 0) (hvars : vars.size > 0)
    (i : Nat) (hi : i < vars.size - 1) :
    overflowClause n vars k auxOffset i ∈ seqCounterClausesAux n vars k auxOffset := by
  unfold seqCounterClausesAux seqCounterOverflowClauses overflowClause getCounterVar getCounterVarAux
  have hk' : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk
  have hvars' : vars.size ≠ 0 := Nat.pos_iff_ne_zero.mp hvars
  simp only [hvars', hk', or_self, ↓reduceIte]
  apply List.mem_append_right
  rw [List.mem_map]
  refine ⟨i, ?_, ?_⟩
  · exact List.mem_range.mpr hi
  · rfl

/-- Extract overflow clause property: s[i, k-1] = true → x_{i+1} = false -/
lemma overflow_clause_implies (σ : Assignment n) (vars : Array (PropVar n))
    (k auxOffset : Nat) (hk : k > 0) (hvars : vars.size > 0)
    (hsat : CNF.eval σ (seqCounterClausesAux n vars k auxOffset) = true)
    (i : Nat) (hi : i + 1 < vars.size) :
    σ (getCounterVar n vars k auxOffset i (k - 1)) = true →
    σ vars[i + 1]! = false := by
  intro hs_true
  have hi' : i < vars.size - 1 := Nat.lt_sub_of_add_lt hi
  have hclause_mem := overflow_clause_mem n vars k auxOffset hk hvars i hi'
  rw [CNF.eval] at hsat
  have hclause_sat : Clause.eval σ (overflowClause n vars k auxOffset i) = true := by
    exact List.all_eq_true.mp hsat _ hclause_mem
  unfold overflowClause Clause.eval at hclause_sat
  simp only [List.any_cons, List.any_nil, Bool.or_false] at hclause_sat
  simp only [Literal.eval, Literal.neg] at hclause_sat
  rw [hs_true] at hclause_sat
  have h_true_ne_false : (true == false) = false := by decide
  rw [h_true_ne_false, Bool.false_or] at hclause_sat
  exact beq_iff_eq.mp hclause_sat

/-- Main soundness lemma: overflow clauses + counter invariant imply count ≤ k -/
lemma seqCounter_overflow_bound (σ : Assignment n) (vars : Array (PropVar n))
    (k auxOffset : Nat) (hk : k > 0) (hvars : vars.size > 0) (_hlen : vars.size > k)
    (hsat : CNF.eval σ (seqCounterClausesAux n vars k auxOffset) = true) :
    (vars.toList.map σ).countP id ≤ k := by
  let xs := vars.toList.map σ
  have hxs_len : xs.length = vars.size := by simp [xs]
  apply overflow_property_implies_count_le xs k hk
  intro i hi hxi1_true
  by_contra h_not_lt
  have h_count_ge : countTruePrefix xs i ≥ k := Nat.le_of_not_lt h_not_lt
  have hi_bound : i < vars.size := by
    rw [← hxs_len]
    exact Nat.lt_of_succ_lt hi
  have hk1_lt : k - 1 < k := Nat.sub_lt hk (Nat.one_pos)
  have hs_true := count_ge_implies_counter_true σ vars k auxOffset hsat i (k - 1) hi_bound hk1_lt
  have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk
  rw [hk_eq] at hs_true
  have hs := hs_true h_count_ge
  have hi1_bound : i + 1 < vars.size := by rw [← hxs_len]; exact hi
  have hx_false := overflow_clause_implies σ vars k auxOffset hk hvars hsat i hi1_bound hs
  simp only [xs] at hxi1_true
  rw [List.getElem?_map] at hxi1_true
  have hi1_list_bound : i + 1 < vars.toList.length := by simp [hi1_bound]
  rw [List.getElem?_eq_getElem hi1_list_bound] at hxi1_true
  simp only [Option.map_some] at hxi1_true
  have hx_true : σ vars.toList[i + 1] = true := Option.some.inj hxi1_true
  simp only [Array.getElem_toList] at hx_true
  have heq_getD : vars[i + 1]! = vars[i + 1] := by
    simp only [getElem!_def, Array.getElem?_eq_getElem hi1_bound]
  rw [heq_getD] at hx_false
  rw [hx_true] at hx_false
  exact Bool.false_ne_true hx_false.symm

lemma eval_neg_map_all_false {n : Nat} (σ : Assignment n) (vars : List (PropVar n))
    (hsat : CNF.eval σ (vars.map fun v => [Literal.neg v]) = true) :
    (vars.map σ).countP id = 0 := by
  induction vars with
  | nil => simp
  | cons v vs ih =>
    simp only [List.map_cons, CNF.eval, List.all_cons, Bool.and_eq_true] at hsat
    obtain ⟨hclause, hrest⟩ := hsat
    simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false] at hclause
    simp only [Literal.eval, Literal.neg] at hclause
    rw [beq_iff_eq] at hclause
    simp only [List.map_cons, List.countP_cons]
    rw [hclause]
    simp only [id_eq, Bool.false_eq_true, ite_false, Nat.add_zero]
    exact ih hrest

theorem encodeAtMostK_sound {n : Nat} (σ : Assignment n) (vars : List (PropVar n)) (k auxOffset : Nat)
    (hsat : CNF.eval σ (encodeAtMostK n vars k auxOffset).1 = true) :
    (vars.map σ).countP id ≤ k := by
  unfold encodeAtMostK at hsat
  split at hsat
  case isTrue hk0 =>
    have hcount := eval_neg_map_all_false σ vars hsat
    simp only [hcount, Nat.zero_le]
  case isFalse hk0 =>
    split at hsat
    case isTrue hlen =>
      have hcount : (vars.map σ).countP id ≤ (vars.map σ).length := List.countP_le_length ..
      simp only [List.length_map] at hcount
      exact Nat.le_trans hcount hlen
    case isFalse hlen =>
      split at hsat
      case isTrue hvars0 =>
        have : vars = [] := List.length_eq_zero_iff.mp hvars0
        subst this
        simp only [List.map_nil, List.countP_nil, Nat.zero_le]
      case isFalse hvars0 =>
        have hk_pos : k > 0 := Nat.pos_of_ne_zero hk0
        have hvars_pos : vars.length > 0 := Nat.pos_of_ne_zero hvars0
        have hlen_gt : vars.length > k := Nat.gt_of_not_le hlen
        unfold seqCounterClauses at hsat
        have hvars_size : vars.toArray.size > 0 := by simp [hvars_pos]
        have hlen_size : vars.toArray.size > k := by simp [hlen_gt]
        have hbound := seqCounter_overflow_bound σ vars.toArray k auxOffset hk_pos hvars_size hlen_size hsat
        simp only at hbound
        exact hbound

/-! ## Completeness Proof

If at most k inputs are true, there exists an assignment extending σ that satisfies the CNF.

Key insight: The canonical assignment (where counter vars reflect actual counts) satisfies all clauses.
-/

/-- Canonical counter value: s[row,col] = true iff countTruePrefix xs row ≥ col + 1 -/
def canonicalCounterValue (xs : List Bool) (row col : Nat) : Bool :=
  decide (countTruePrefix xs row ≥ col + 1)

/-- Canonical assignment extends σ by setting counter auxiliary variables to their canonical values.
    The auxiliary variable layout (following getCounterVar):
    - Row 0, col 0: uses vars[0]! (NOT an aux var)
    - Row 0, col j (j > 0): uses .aux (auxOffset + j - 1)
    - Row i (i > 0), col j: uses .aux (auxOffset + (k-1) + (i-1)*k + j)
-/
def canonicalAssignment (n : Nat) (σ : Assignment n) (vars : List (PropVar n))
    (k auxOffset : Nat) : Assignment n := fun v =>
  match v with
  | .edge i j h => σ (.edge i j h)
  | .aux idx =>
    let xs := vars.map σ
    let numVars := vars.length
    if idx < auxOffset then
      σ (.aux idx)  -- Before counter range: preserve σ
    else if idx < auxOffset + k - 1 then
      let col := idx - auxOffset + 1
      canonicalCounterValue xs 0 col
    else
      let baseIdx := idx - (auxOffset + (k - 1))
      let row := baseIdx / k + 1
      let col := baseIdx % k
      if row < numVars then
        canonicalCounterValue xs row col
      else
        σ (.aux idx)  -- Beyond counter range: preserve σ

/-- The canonical assignment agrees with σ on input variables that are edge types -/
lemma canonicalAssignment_edge (n : Nat) (σ : Assignment n) (vars : List (PropVar n))
    (k auxOffset : Nat) (i j : Fin n) (h : i < j) :
    canonicalAssignment n σ vars k auxOffset (.edge i j h) = σ (.edge i j h) := rfl

/-- Canonical value for counter variable at (row, col) where row > 0 -/
lemma canonicalAssignment_counter_row_pos {n : Nat} (σ : Assignment n) (vars : List (PropVar n))
    (k auxOffset : Nat) (row col : Nat) (hrow : row > 0) (hrow_bound : row < vars.length)
    (hcol : col < k) (hk : k > 0) :
    canonicalAssignment n σ vars k auxOffset (getCounterVar n vars.toArray k auxOffset row col)
    = canonicalCounterValue (vars.map σ) row col := by
  unfold canonicalAssignment getCounterVar
  simp only [Nat.pos_iff_ne_zero.mp hrow, ↓reduceIte]
  have hidx_not_small : ¬(auxOffset + (k - 1) + (row - 1) * k + col < auxOffset) := by omega
  have hidx_not_row0 : ¬(auxOffset + (k - 1) + (row - 1) * k + col < auxOffset + k - 1) := by omega
  simp only [hidx_not_small, ↓reduceIte, hidx_not_row0]
  have hbaseIdx : auxOffset + (k - 1) + (row - 1) * k + col - (auxOffset + (k - 1)) = (row - 1) * k + col := by omega
  simp only [hbaseIdx]
  have hdiv : ((row - 1) * k + col) / k = row - 1 := by
    have h1 : (row - 1) * k + col = col + (row - 1) * k := by omega
    rw [h1, Nat.add_mul_div_right _ _ hk]
    simp only [Nat.div_eq_of_lt hcol, Nat.zero_add]
  have hmod : ((row - 1) * k + col) % k = col := by
    have h1 : (row - 1) * k + col = col + (row - 1) * k := by omega
    rw [h1, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt hcol
  simp only [hdiv, hmod]
  have hrow_eq : row - 1 + 1 = row := Nat.sub_add_cancel hrow
  simp only [hrow_eq, hrow_bound, ↓reduceIte]

/-- Canonical value for counter variable at row 0, col > 0 -/
lemma canonicalAssignment_counter_row0_pos {n : Nat} (σ : Assignment n) (vars : List (PropVar n))
    (k auxOffset : Nat) (col : Nat) (hcol_pos : col > 0) (hcol : col < k) :
    canonicalAssignment n σ vars k auxOffset (getCounterVar n vars.toArray k auxOffset 0 col)
    = canonicalCounterValue (vars.map σ) 0 col := by
  unfold canonicalAssignment getCounterVar
  simp only [↓reduceIte, Nat.pos_iff_ne_zero.mp hcol_pos]
  have hidx := auxOffset + col - 1
  have hidx_ge : auxOffset + col - 1 ≥ auxOffset := by omega
  have hidx_in_row0 : auxOffset + col - 1 < auxOffset + k - 1 := by omega
  have hidx_not_small : ¬(auxOffset + col - 1 < auxOffset) := by omega
  simp only [hidx_not_small, hidx_in_row0, ↓reduceIte]
  have hcol_eq : auxOffset + col - 1 - auxOffset + 1 = col := by omega
  simp only [hcol_eq]

/-- Helper: countTruePrefix is bounded by i+1 -/
lemma countTruePrefix_le_succ (xs : List Bool) (i : Nat) : countTruePrefix xs i ≤ i + 1 := by
  unfold countTruePrefix
  have h : (xs.take (i + 1)).countP id ≤ (xs.take (i + 1)).length := List.countP_le_length ..
  calc (xs.take (i + 1)).countP id ≤ (xs.take (i + 1)).length := h
       _ ≤ i + 1 := List.length_take_le (i + 1) xs

/-- Helper: If count(i+1) ≥ j+1 and x_{i+1} = false, then count(i) ≥ j+1 -/
lemma countTruePrefix_ge_of_succ_false (xs : List Bool) (i j : Nat)
    (hi : i + 1 < xs.length)
    (hcount : countTruePrefix xs (i + 1) ≥ j + 1)
    (hxi : xs[i + 1]! = false) :
    countTruePrefix xs i ≥ j + 1 := by
  rw [countTruePrefix_succ xs i hi, hxi] at hcount
  simp at hcount
  exact hcount

/-- Helper: count increases by at most 1 at each step -/
lemma countTruePrefix_succ_le (xs : List Bool) (i : Nat) (hi : i + 1 < xs.length) :
    countTruePrefix xs (i + 1) ≤ countTruePrefix xs i + 1 := by
  rw [countTruePrefix_succ xs i hi]
  split <;> omega

/-- Helper: count is monotonically increasing -/
lemma countTruePrefix_mono (xs : List Bool) (i : Nat) (hi : i + 1 < xs.length) :
    countTruePrefix xs i ≤ countTruePrefix xs (i + 1) := by
  rw [countTruePrefix_succ xs i hi]
  split <;> omega

/-- Helper: count of full list equals count of last prefix -/
lemma countTruePrefix_last (xs : List Bool) (hne : xs.length > 0) :
    xs.countP id = countTruePrefix xs (xs.length - 1) := by
  unfold countTruePrefix
  congr 1
  simp only [Nat.sub_add_cancel hne, List.take_length]

/-- Helper: if xs[i+1] = true then count(i+1) ≥ 1 -/
lemma countTruePrefix_ge_one_of_true (xs : List Bool) (i : Nat) (hi : i + 1 < xs.length)
    (hxi : xs[i + 1]! = true) :
    countTruePrefix xs (i + 1) ≥ 1 := by
  unfold countTruePrefix
  have htake : xs.take (i + 1 + 1) = xs.take (i + 1) ++ [xs[i + 1]!] := by
    rw [List.take_succ]
    simp only [getElem!_def, List.getElem?_eq_getElem hi, Option.toList_some]
  rw [htake, List.countP_append, List.countP_singleton, hxi]
  simp only [id_eq, ↓reduceIte]
  omega

/-- Helper: if count(i) ≥ k and xs[i+1] = true, then count(i+1) > k -/
lemma countTruePrefix_overflow (xs : List Bool) (i : Nat) (k : Nat)
    (hi : i + 1 < xs.length)
    (hcount_i : countTruePrefix xs i ≥ k)
    (hxi : xs[i + 1]! = true) :
    countTruePrefix xs (i + 1) > k := by
  rw [countTruePrefix_succ xs i hi, hxi]
  simp only [↓reduceIte]
  omega

/-- Helper: canonical assignment agrees with σ on edge variables -/
lemma canonical_edge_agree {n : Nat} (σ : Assignment n) (vars : List (PropVar n))
    (k auxOffset : Nat) (i j : Fin n) (h : i < j) :
    canonicalAssignment n σ vars k auxOffset (.edge i j h) = σ (.edge i j h) := rfl

/-- Key lemma: canonical assignment satisfies init clauses -/
lemma canonical_sat_init {n : Nat} (σ : Assignment n) (vars : List (PropVar n))
    (k auxOffset : Nat) (hk : k > 1) (j : Nat) (hj_pos : j > 0) (hjk : j < k) :
    canonicalAssignment n σ vars k auxOffset
      (getCounterVar n vars.toArray k auxOffset 0 j) = false := by
  unfold canonicalAssignment getCounterVar
  simp only [Nat.pos_iff_ne_zero.mp hj_pos, ↓reduceIte]
  have hidx_not_small : ¬(auxOffset + j - 1 < auxOffset) := by omega
  have hidx_in_row0 : auxOffset + j - 1 < auxOffset + k - 1 := by omega
  simp only [hidx_not_small, hidx_in_row0, ↓reduceIte]
  have hcol_eq : auxOffset + j - 1 - auxOffset + 1 = j := by omega
  simp only [hcol_eq]
  unfold canonicalCounterValue
  have h1 := countTruePrefix_le_succ (vars.map σ) 0
  simp only [Nat.zero_add] at h1
  have hlt : countTruePrefix (vars.map σ) 0 < j + 1 := by omega
  have hnotge : ¬(countTruePrefix (vars.map σ) 0 ≥ j + 1) := Nat.not_le.mpr hlt
  simp only [decide_eq_false hnotge]

/-- Helper: canonical counter value for any row,col in range.
    Requires hvars_edge to handle the (0,0) case where vars[0] must be an edge variable. -/
lemma canonical_counter_value {n : Nat} (σ : Assignment n) (vars : List (PropVar n))
    (k auxOffset : Nat) (hk : k > 0) (row col : Nat) (hrow : row < vars.length) (hcol : col < k)
    (hvars_edge : ∀ v ∈ vars, ∃ i j h, v = .edge i j h) :
    canonicalAssignment n σ vars k auxOffset (getCounterVar n vars.toArray k auxOffset row col)
    = canonicalCounterValue (vars.map σ) row col := by
  cases row with
  | zero =>
    cases col with
    | zero =>
      unfold getCounterVar canonicalAssignment canonicalCounterValue
      simp only [↓reduceIte]
      have hvars_pos : vars.length > 0 := Nat.lt_of_le_of_lt (Nat.zero_le 0) hrow
      have hv0_mem : vars[0]'hvars_pos ∈ vars := List.getElem_mem ..
      obtain ⟨i, j, h, hv0_eq⟩ := hvars_edge (vars[0]'hvars_pos) hv0_mem
      have hget : vars.toArray[0]! = vars[0]'hvars_pos := by
        simp only [getElem!_def]
        have hsize : vars.toArray.size > 0 := by simp [hvars_pos]
        rw [Array.getElem?_eq_getElem hsize, List.getElem_toArray]
      rw [hget, hv0_eq]
      unfold countTruePrefix
      have hxs_take : (vars.map σ).take 1 = [σ (vars[0]'hvars_pos)] := by
        match vars, hvars_pos with
        | v :: vs, _ =>
          simp only [List.map_cons, List.take_succ_cons, List.take_zero, List.getElem_cons_zero]
      rw [hxs_take, hv0_eq]
      simp only [List.countP_singleton, id_eq]
      cases hσ : σ (.edge i j h) <;> simp
    | succ col' =>
      exact canonicalAssignment_counter_row0_pos σ vars k auxOffset (col' + 1) (Nat.succ_pos col') hcol
  | succ row' =>
    exact canonicalAssignment_counter_row_pos σ vars k auxOffset (row' + 1) col (Nat.succ_pos row')
          hrow hcol hk

/-- Key lemma: under canonical assignment, s[i,j] = true iff count ≥ j+1 -/
lemma canonical_counter_iff {n : Nat} (σ : Assignment n) (vars : List (PropVar n))
    (k auxOffset : Nat) (hk : k > 0) (_hvars : vars.length > 0)
    (i j : Nat) (hi : i < vars.length) (hj : j < k)
    (hvars_edge : ∀ v ∈ vars, ∃ i j h, v = .edge i j h) :
    canonicalAssignment n σ vars k auxOffset (getCounterVar n vars.toArray k auxOffset i j) = true ↔
    countTruePrefix (vars.map σ) i ≥ j + 1 := by
  rw [canonical_counter_value σ vars k auxOffset hk i j hi hj hvars_edge]
  unfold canonicalCounterValue
  simp only [decide_eq_true_iff]

/-- Main completeness theorem: at most k true implies CNF satisfiable.

    Note: We require that all variables in `vars` are edge variables (not auxiliary).
    This is the standard case for degree constraints where vars contains edge variables.
    The auxiliary variables are used internally by the sequential counter encoding. -/
theorem encodeAtMostK_complete {n : Nat} (σ : Assignment n) (vars : List (PropVar n)) (k auxOffset : Nat)
    (hcount : (vars.map σ).countP id ≤ k)
    (hvars_edge : ∀ v ∈ vars, ∃ i j h, v = .edge i j h) :
    ∃ σ', (∀ v ∈ vars, σ' v = σ v) ∧
          CNF.eval σ' (encodeAtMostK n vars k auxOffset).1 = true := by
  unfold encodeAtMostK
  by_cases hk0 : k = 0
  · -- k = 0: all vars must be false
    simp only [hk0, ↓reduceIte]
    refine ⟨σ, fun _ _ => rfl, ?_⟩
    rw [CNF.eval]
    apply List.all_eq_true.mpr
    intro clause hclause
    simp only [List.mem_map] at hclause
    obtain ⟨v, hv, hclause_eq⟩ := hclause
    subst hclause_eq
    simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Literal.eval, Literal.neg]
    have hall_false : ∀ v' ∈ vars, σ v' = false := by
      intro v' hv'
      by_contra h
      have hv'_true : σ v' = true := by
        cases hval : σ v' with
        | false => contradiction
        | true => rfl
      have hge1 : (vars.map σ).countP id ≥ 1 := by
        have hmem : σ v' ∈ vars.map σ := List.mem_map_of_mem (f := σ) hv'
        rw [hv'_true] at hmem
        simp
        use v'
      simp only [hk0] at hcount
      omega
    rw [hall_false v hv]
    rfl
  · -- k ≠ 0
    by_cases hlen : vars.length ≤ k
    · -- vars.length ≤ k: trivially satisfiable (empty CNF)
      simp only [hk0, hlen, ↓reduceIte]
      exact ⟨σ, fun _ _ => rfl, rfl⟩
    · -- vars.length > k
      by_cases hlen0 : vars.length = 0
      · -- vars.length = 0: contradiction with vars.length > k and k ≥ 0
        omega
      · -- Full sequential counter encoding case
        simp only [hk0, hlen, hlen0, ↓reduceIte]
        have hk_pos : k > 0 := Nat.pos_of_ne_zero hk0
        have hvars_pos : vars.length > 0 := Nat.pos_of_ne_zero hlen0
        have hlen_gt : vars.length > k := Nat.gt_of_not_le hlen
        let xs := vars.map σ
        refine ⟨canonicalAssignment n σ vars k auxOffset, ?_, ?_⟩
        · intro v hv
          obtain ⟨i, j, h, hv_eq⟩ := hvars_edge v hv
          subst hv_eq
          exact canonicalAssignment_edge n σ vars k auxOffset i j h
        · unfold seqCounterClauses
          rw [CNF.eval]
          apply List.all_eq_true.mpr
          intro clause hclause
          unfold seqCounterClausesAux seqCounterBaseClauses seqCounterOverflowClauses at hclause
          have hvars_size_pos : vars.toArray.size ≠ 0 := by
            exact hlen0
          have hk_ne_zero : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk_pos
          simp only [hvars_size_pos, hk_ne_zero, or_self, ↓reduceIte] at hclause
          let σ' := canonicalAssignment n σ vars k auxOffset
          have hCanon : ∀ row col, row < vars.length → col < k →
              σ' (getCounterVar n vars.toArray k auxOffset row col)
              = canonicalCounterValue xs row col := fun row col hrow hcol =>
            canonical_counter_value σ vars k auxOffset hk_pos row col hrow hcol hvars_edge
          have hEdge : ∀ i : Nat, i + 1 < vars.length →
              σ' vars.toArray[i + 1]! = σ vars.toArray[i + 1]! := fun i hi => by
            have hmem : vars.toArray[i + 1]! ∈ vars := by
              have hsize : i + 1 < vars.toArray.size := by simp [hi]
              simp only [getElem!_def, Array.getElem?_eq_getElem hsize]
              exact List.getElem_mem (by simp [hi])
            obtain ⟨a, b, h, heq⟩ := hvars_edge _ hmem
            simp only [getElem!_def] at heq ⊢
            have hsize : i + 1 < vars.toArray.size := by simp [hi]
            simp only [Array.getElem?_eq_getElem hsize] at heq ⊢
            rw [heq]
            exact canonicalAssignment_edge n σ vars k auxOffset a b h
          rcases List.mem_append.mp hclause with hinit_transfer | hoverflow
          rcases List.mem_append.mp hinit_transfer with hinit | htransfer
          · simp only [List.mem_map, List.mem_range] at hinit
            obtain ⟨j, hj_range, hclause_eq⟩ := hinit
            subst hclause_eq
            simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
                       Literal.eval, Literal.neg]
            simp only [canonicalAssignment]
            have hidx : auxOffset + (j + 1) - 1 = auxOffset + j := by omega
            simp only [hidx]
            have h_not_small : ¬(auxOffset + j < auxOffset) := by omega
            have h_in_row0 : auxOffset + j < auxOffset + k - 1 := by omega
            simp only [h_not_small, h_in_row0, ↓reduceIte]
            have hcol_eq : auxOffset + j - auxOffset + 1 = j + 1 := by omega
            simp only [hcol_eq]
            simp only [canonicalCounterValue]
            have h1 := countTruePrefix_le_succ xs 0
            simp only [Nat.zero_add] at h1
            have hlt : countTruePrefix xs 0 < j + 1 + 1 := by omega
            simp
            apply hlt
          · simp only [List.mem_flatMap, List.mem_range] at htransfer
            obtain ⟨i, hi_range, hclause_in_transfer⟩ := htransfer
            have hsize_eq : vars.toArray.size = vars.length := by simp
            have hi : i + 1 < vars.length := by rw [← hsize_eq]; omega
            have hi' : i < vars.length := Nat.lt_of_succ_lt hi
            simp only [List.mem_append, List.mem_flatMap,
                       List.mem_range, List.mem_cons] at hclause_in_transfer
            rcases hclause_in_transfer with hc1 | hj_clauses
            · -- hc1 is clause = [...] ∨ clause ∈ [], simplify and extract equation
              simp only [List.mem_nil_iff, or_false] at hc1
              subst hc1
              simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
                         Literal.eval, Literal.neg, Literal.pos, Bool.or_eq_true,
                         beq_iff_eq]
              by_cases hxi : σ' vars.toArray[i + 1]! = true
              · right
                have hcount_ge : countTruePrefix xs (i + 1) ≥ 1 := by
                  rw [hEdge i hi] at hxi
                  have hxi_xs : xs[i + 1]! = true := by
                    simp only [xs, getElem!_def, List.getElem?_map]
                    have hsize : i + 1 < vars.toArray.size := by simp [hi]
                    simp only [List.getElem?_eq_getElem hi, Option.map_some]
                    simp only [getElem!_def, Array.getElem?_eq_getElem hsize] at hxi
                    rw [List.getElem_toArray] at hxi
                    exact hxi
                  have hxs_len : xs.length = vars.length := by simp [xs]
                  have hi_xs : i + 1 < xs.length := by simp [hxs_len, hi]
                  exact countTruePrefix_ge_one_of_true xs i hi_xs hxi_xs
                rw [← getCounterVar_eq_getCounterVarAux]
                have hcanon_result := hCanon (i + 1) 0 hi (by omega : 0 < k)
                simp only [σ'] at hcanon_result ⊢
                rw [hcanon_result]
                unfold canonicalCounterValue
                simp only [decide_eq_true_iff]
                exact hcount_ge
              · left
                exact Bool.eq_false_iff.mpr hxi
            · obtain ⟨j, hj_range, hclause_in_j⟩ := hj_clauses
              have hj : j < k := hj_range
              simp only [List.mem_nil_iff, or_false] at hclause_in_j
              rcases hclause_in_j with (hc2 | hc3) | hinc
              · subst hc2
                simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
                           Literal.eval, Literal.neg, Literal.pos, Bool.or_eq_true,
                           beq_iff_eq]
                by_cases hs_prev : σ' (getCounterVar n vars.toArray k auxOffset i j) = true
                · right
                  rw [hCanon i j hi' hj] at hs_prev
                  unfold canonicalCounterValue at hs_prev
                  simp only [decide_eq_true_iff] at hs_prev
                  have hxs_len : xs.length = vars.length := by simp [xs]
                  have hi_xs : i + 1 < xs.length := by simp [hxs_len, hi]
                  have hmono := countTruePrefix_mono xs i hi_xs
                  have hcount_succ : countTruePrefix xs (i + 1) ≥ j + 1 := Nat.le_trans hs_prev hmono
                  have hcanon_result := hCanon (i + 1) j hi hj
                  simp only [σ'] at hcanon_result ⊢
                  rw [← getCounterVar_eq_getCounterVarAux, hcanon_result]
                  unfold canonicalCounterValue
                  simp only [decide_eq_true_iff]
                  exact hcount_succ
                · left
                  exact Bool.eq_false_iff.mpr hs_prev
              · subst hc3
                simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
                           Literal.eval, Literal.neg, Literal.pos, Bool.or_eq_true,
                           beq_iff_eq]
                by_cases hs_curr : σ' (getCounterVar n vars.toArray k auxOffset (i + 1) j) = true
                · -- s[i+1,j] = true, need s[i,j] = true or x_{i+1} = true
                  rw [hCanon (i + 1) j hi hj] at hs_curr
                  unfold canonicalCounterValue at hs_curr
                  simp only [decide_eq_true_iff] at hs_curr
                  by_cases hxi : σ' vars.toArray[i + 1]! = true
                  · right; left; exact hxi
                  · left
                    have hxi_false := Bool.eq_false_iff.mpr hxi
                    rw [hEdge i hi] at hxi_false
                    have hxi_xs : xs[i + 1]! = false := by
                      simp only [xs, getElem!_def, List.getElem?_map]
                      have hsize : i + 1 < vars.toArray.size := by simp [hi]
                      simp only [getElem!_def, Array.getElem?_eq_getElem hsize] at hxi_false
                      simp only [List.getElem?_eq_getElem hi, Option.map_some]
                      have heq : vars[i + 1] = vars.toArray[i + 1] :=
                        (List.getElem_toArray (xs := vars) (i := i + 1) hsize).symm
                      rw [heq]
                      exact hxi_false
                    have hxs_len : xs.length = vars.length := by simp [xs]
                    have hi_xs : i + 1 < xs.length := by simp [hxs_len, hi]
                    have hcount_eq := countTruePrefix_ge_of_succ_false xs i j hi_xs hs_curr hxi_xs
                    have hcanon_result := hCanon i j hi' hj
                    simp only [σ'] at hcanon_result ⊢
                    rw [← getCounterVar_eq_getCounterVarAux, hcanon_result]
                    unfold canonicalCounterValue
                    simp only [decide_eq_true_iff]
                    exact hcount_eq
                · right; right
                  exact Bool.eq_false_iff.mpr hs_curr
              · by_cases hj_lt : j < k - 1
                · simp only [hj_lt, ↓reduceIte, List.mem_cons] at hinc
                  rcases hinc with hc4 | hc5
                  · subst hc4
                    simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
                               Literal.eval, Literal.neg, Literal.pos, Bool.or_eq_true,
                               beq_iff_eq]
                    by_cases hs_prev : σ' (getCounterVar n vars.toArray k auxOffset i j) = true
                    · by_cases hxi : σ' vars.toArray[i + 1]! = true
                      · right; right
                        rw [hCanon i j hi' hj] at hs_prev
                        unfold canonicalCounterValue at hs_prev
                        simp only [decide_eq_true_iff] at hs_prev
                        rw [hEdge i hi] at hxi
                        have hxi_xs : xs[i + 1]! = true := by
                          simp only [xs, getElem!_def, List.getElem?_map]
                          have hsize : i + 1 < vars.toArray.size := by simp [hi]
                          simp only [getElem!_def, Array.getElem?_eq_getElem hsize] at hxi
                          simp only [List.getElem?_eq_getElem hi, Option.map_some]
                          have heq : vars[i + 1] = vars.toArray[i + 1] :=
                            (List.getElem_toArray (xs := vars) (i := i + 1) hsize).symm
                          rw [heq]
                          exact hxi
                        have hxs_len : xs.length = vars.length := by simp [xs]
                        have hi_xs : i + 1 < xs.length := by simp [hxs_len, hi]
                        have hcount_succ : countTruePrefix xs (i + 1) ≥ j + 1 + 1 := by
                          rw [countTruePrefix_succ xs i hi_xs, hxi_xs]
                          simp only [↓reduceIte]
                          omega
                        have hj1 : j + 1 < k := Nat.add_lt_of_lt_sub hj_lt
                        have hcanon_result := hCanon (i + 1) (j + 1) hi hj1
                        simp only [σ'] at hcanon_result ⊢
                        rw [← getCounterVar_eq_getCounterVarAux, hcanon_result]
                        unfold canonicalCounterValue
                        simp only [decide_eq_true_iff]
                        exact hcount_succ
                      · right; left
                        exact Bool.eq_false_iff.mpr hxi
                    · left
                      exact Bool.eq_false_iff.mpr hs_prev
                  · -- Need: s[i,j] = true ∨ s[i+1,j+1] = false
                    simp only [List.mem_nil_iff, or_false] at hc5
                    subst hc5
                    simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
                               Literal.eval, Literal.neg, Literal.pos, Bool.or_eq_true,
                               beq_iff_eq]
                    by_cases hs_prev : σ' (getCounterVar n vars.toArray k auxOffset i j) = true
                    · left; exact hs_prev
                    · right
                      have hs_prev_false := Bool.eq_false_iff.mpr hs_prev
                      rw [hCanon i j hi' hj] at hs_prev_false
                      unfold canonicalCounterValue at hs_prev_false
                      simp only [decide_eq_false_iff_not] at hs_prev_false
                      have hcount_prev_lt : countTruePrefix xs i < j + 1 := Nat.lt_of_not_le hs_prev_false
                      have hxs_len : xs.length = vars.length := by simp [xs]
                      have hi_xs : i + 1 < xs.length := by simp [hxs_len, hi]
                      have hmono := countTruePrefix_succ_le xs i hi_xs
                      have hcount_lt : countTruePrefix xs (i + 1) < j + 1 + 1 := by omega
                      have hj1 : j + 1 < k := Nat.add_lt_of_lt_sub hj_lt
                      have hcanon_result := hCanon (i + 1) (j + 1) hi hj1
                      simp only [σ'] at hcanon_result ⊢
                      rw [← getCounterVar_eq_getCounterVarAux, hcanon_result]
                      unfold canonicalCounterValue
                      simp only [decide_eq_false_iff_not]
                      exact Nat.not_le.mpr hcount_lt
                · simp only [hj_lt, ↓reduceIte, List.not_mem_nil] at hinc
          · simp only [List.mem_map, List.mem_range] at hoverflow
            obtain ⟨i, hi_range, hclause_eq⟩ := hoverflow
            subst hclause_eq
            have hi : i + 1 < vars.length := by exact Nat.add_lt_of_lt_sub hi_range
            have hi' : i < vars.length := Nat.lt_of_succ_lt hi
            simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
                       Literal.eval, Literal.neg, Bool.or_eq_true, beq_iff_eq]
            by_cases hs_prev : σ' (getCounterVar n vars.toArray k auxOffset i (k - 1)) = true
            · right
              rw [hCanon i (k - 1) hi' (Nat.sub_lt hk_pos Nat.one_pos)] at hs_prev
              unfold canonicalCounterValue at hs_prev
              simp only [decide_eq_true_iff] at hs_prev
              have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk_pos
              rw [hk_eq] at hs_prev
              by_contra hxi_ne
              have hxi : σ' vars.toArray[i + 1]! = true := by
                cases hb : σ' vars.toArray[i + 1]!
                · exact absurd hb hxi_ne
                · rfl
              rw [hEdge i hi] at hxi
              have hxi_xs : xs[i + 1]! = true := by
                simp only [xs, getElem!_def, List.getElem?_map]
                have hsize : i + 1 < vars.toArray.size := by simp [hi]
                simp only [getElem!_def, Array.getElem?_eq_getElem hsize] at hxi
                simp only [List.getElem?_eq_getElem hi, Option.map_some]
                have heq : vars[i + 1] = vars.toArray[i + 1] :=
                  (List.getElem_toArray (xs := vars) (i := i + 1) hsize).symm
                rw [heq]
                exact hxi
              have hxs_len : xs.length = vars.length := by simp [xs]
              have hi_xs : i + 1 < xs.length := by simp [hxs_len, hi]
              have hcount_overflow := countTruePrefix_overflow xs i k hi_xs hs_prev hxi_xs
              have hprefix_le_total : countTruePrefix xs (i + 1) ≤ xs.countP id := by
                unfold countTruePrefix
                have htake_le : (xs.take (i + 1 + 1)).countP id ≤ xs.countP id := by
                  have h : List.Sublist (xs.take (i + 1 + 1)) xs := List.take_sublist (i + 1 + 1) xs
                  exact h.countP_le (p := id)
                exact htake_le
              have hxs_eq : xs.countP id = (vars.map σ).countP id := rfl
              rw [hxs_eq] at hprefix_le_total
              omega
            · left
              exact Bool.eq_false_iff.mpr hs_prev

/-! ## Correctness Theorem -/

/-- Correctness: CNF satisfiable iff at most k are true.
    Requires that all variables in vars are edge variables. -/
theorem encodeAtMostK_correct {n : Nat} (vars : List (PropVar n)) (k auxOffset : Nat)
    (hvars_edge : ∀ v ∈ vars, ∃ i j h, v = .edge i j h) :
    ∀ σ : Assignment n,
      (∃ σ', (∀ v ∈ vars, σ' v = σ v) ∧
             CNF.eval σ' (encodeAtMostK n vars k auxOffset).1 = true) ↔
      (vars.map σ).countP id ≤ k := by
  intro σ
  constructor
  · intro ⟨σ', hext, hsat⟩
    have hcount := encodeAtMostK_sound σ' vars k auxOffset hsat
    have heq : (vars.map σ').countP id = (vars.map σ).countP id := by
      congr 1
      exact List.map_congr_left hext
    rw [heq] at hcount
    exact hcount
  · intro hcount
    exact encodeAtMostK_complete σ vars k auxOffset hcount hvars_edge

/-! ## AtLeastK Theorems -/

/-- Soundness for encodeAtLeastK: CNF satisfied implies at least k are true -/
theorem encodeAtLeastK_sound {n : Nat} (σ : Assignment n) (vars : List (PropVar n)) (k auxOffset : Nat)
    (hsat : CNF.eval σ (encodeAtLeastK n vars k auxOffset).1 = true) :
    (vars.map σ).countP id ≥ k := by
  unfold encodeAtLeastK at hsat
  split at hsat
  case isTrue hk0 =>
    simp only [hk0, Nat.zero_le]
  case isFalse hk0 =>
    split at hsat
    case isTrue hkgt =>
      simp only [CNF.eval, List.all_eq_true, List.mem_singleton] at hsat
      have hempty := hsat [] rfl
      simp only [Clause.eval, List.any_nil] at hempty
      exact absurd hempty Bool.false_ne_true
    case isFalse hkgt =>
      split at hsat
      case isTrue hkeq =>
        simp only [CNF.eval, List.all_eq_true, List.mem_map] at hsat
        have hall_true : ∀ v ∈ vars, σ v = true := by
          intro v hv
          have hclause := hsat [Literal.pos v] ⟨v, hv, rfl⟩
          simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
                     Literal.eval, Literal.pos, beq_iff_eq] at hclause
          exact hclause
        have hcount : (vars.map σ).countP id = vars.length := by
          rw [List.countP_eq_length_filter]
          conv_rhs => rw [← List.length_map (f := σ)]
          congr 1
          apply List.filter_eq_self.mpr
          intro b hb
          simp only [List.mem_map, id_eq] at hb ⊢
          obtain ⟨v, hv, hvb⟩ := hb
          rw [← hvb]
          exact hall_true v hv
        rw [hcount, hkeq]
        exact Nat.le_refl _
      case isFalse hkeq =>
        have hk_pos : k > 0 := Nat.pos_of_ne_zero hk0
        have hk_lt : k < vars.length := by
          have hle := Nat.not_lt.mp hkgt
          have hne : k ≠ vars.length := hkeq
          exact Nat.lt_of_le_of_ne hle hne
        have hvars_pos : vars.length > 0 := Nat.lt_trans hk_pos hk_lt
        have hvars_ge2 : vars.length ≥ 2 := by omega
        simp only [CNF.eval, List.all_append, Bool.and_eq_true, List.all_eq_true] at hsat
        obtain ⟨hbase, hatLeast⟩ := hsat
        simp only [List.mem_singleton] at hatLeast
        have hfinalCV := hatLeast [Literal.pos (PropVar.aux (auxOffset + (k - 1) +
          (vars.length - 2) * k + (k - 1)))] rfl
        simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
                   Literal.eval, Literal.pos] at hfinalCV
        let xs := vars.map σ
        have hxs_len : xs.length = vars.length := List.length_map ..
        have hlast_row : vars.length - 1 < vars.toArray.size := by
          simp
          omega
        have hlast_col : k - 1 < k := Nat.sub_lt hk_pos Nat.one_pos
        have hCV_eq : PropVar.aux (auxOffset + (k - 1) + (vars.length - 2) * k + (k - 1)) =
            getCounterVar n vars.toArray k auxOffset (vars.length - 1) (k - 1) := by
          unfold getCounterVar
          have hlast_ne_zero : vars.length - 1 ≠ 0 := by omega
          simp only [hlast_ne_zero, ↓reduceIte]
          congr 2
        rw [hCV_eq] at hfinalCV
        have hfinalCV_eq : σ (getCounterVar n vars.toArray k auxOffset (vars.length - 1) (k - 1)) = true :=
          beq_iff_eq.mp hfinalCV
        have hbase_cnf : CNF.eval σ (seqCounterBaseClauses n vars.toArray k auxOffset) = true := by
          rw [CNF.eval, List.all_eq_true]
          exact hbase
        have hcount_ge := counter_true_implies_count_ge_base σ vars.toArray k auxOffset
          hbase_cnf (vars.length - 1) (k - 1) hlast_row hlast_col hfinalCV_eq
        have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk_pos
        rw [hk_eq] at hcount_ge
        have hxs_pos : xs.length > 0 := by rw [hxs_len]; exact hvars_pos
        have hlast := countTruePrefix_last xs hxs_pos
        simp only [xs, hxs_len] at hlast
        rw [hlast]
        exact hcount_ge

/-- Completeness for encodeAtLeastK: at least k true implies CNF satisfiable.
    Note: This encoding uses only base clauses (no overflow), so it enforces only
    "at least k" semantics. For "exactly k", use encodeExactlyK. -/
theorem encodeAtLeastK_complete {n : Nat} (σ : Assignment n) (vars : List (PropVar n)) (k auxOffset : Nat)
    (hcount_ge : (vars.map σ).countP id ≥ k)
    (hvars_edge : ∀ v ∈ vars, ∃ i j h, v = .edge i j h) :
    ∃ σ', (∀ v ∈ vars, σ' v = σ v) ∧
          CNF.eval σ' (encodeAtLeastK n vars k auxOffset).1 = true := by
  unfold encodeAtLeastK
  by_cases hk0 : k = 0
  · -- k = 0: trivially satisfiable (empty CNF)
    simp only [hk0, ↓reduceIte]
    exact ⟨σ, fun _ _ => rfl, rfl⟩
  · -- k ≠ 0
    by_cases hkgt : k > vars.length
    · -- k > vars.length: but count = k ≤ vars.length, contradiction
      have hcount_bound : (vars.map σ).countP id ≤ (vars.map σ).length :=
        List.countP_le_length (p := id) (l := vars.map σ)
      simp only [List.length_map] at hcount_bound
      omega
    · -- k ≤ vars.length
      by_cases hkeq : k = vars.length
      · -- k = vars.length: all vars must be true
        simp only [hkeq, ↓reduceIte, Nat.lt_irrefl]
        by_cases hvars0 : vars.length = 0
        · simp only [hvars0, ↓reduceIte]
          exact ⟨σ, fun _ _ => rfl, rfl⟩
        · simp only [hvars0, ↓reduceIte]
          refine ⟨σ, fun _ _ => rfl, ?_⟩
          rw [CNF.eval, List.all_eq_true]
          intro clause hclause
          rw [List.mem_map] at hclause
          obtain ⟨v, hv, hclause_eq⟩ := hclause
          subst hclause_eq
          simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
                     Literal.eval, Literal.pos, beq_iff_eq]
          have hall_true : ∀ v' ∈ vars, σ v' = true := by
            intro v' hv'
            by_contra h
            have hv'_false : σ v' = false := by
              cases hval : σ v' with
              | true => contradiction
              | false => rfl
            have hlt : (vars.map σ).countP id < vars.length := by
              have hle : (vars.map σ).countP id ≤ (vars.map σ).length := List.countP_le_length
              have hne : (vars.map σ).countP id ≠ (vars.map σ).length := by
                intro heq
                have hall : ∀ x ∈ vars.map σ, id x = true := List.countP_eq_length.mp heq
                have hfalse_mem : σ v' ∈ vars.map σ := List.mem_map_of_mem (f := σ) hv'
                have := hall (σ v') hfalse_mem
                simp [hv'_false] at this
              simp only [List.length_map] at hle hne
              omega
            rw [hkeq] at hcount_ge
            omega
          exact hall_true v hv
      · -- Main case: 0 < k < vars.length
        simp only [hk0, hkgt, hkeq, ↓reduceIte]
        have hk_pos : k > 0 := Nat.pos_of_ne_zero hk0
        have hk_lt : k < vars.length := Nat.lt_of_le_of_ne (Nat.not_lt.mp hkgt) hkeq
        have hvars_pos : vars.length > 0 := Nat.lt_trans hk_pos hk_lt
        have hvars_ge2 : vars.length ≥ 2 := by omega
        let xs := vars.map σ
        refine ⟨canonicalAssignment n σ vars k auxOffset, ?_, ?_⟩
        · intro v hv
          obtain ⟨i, j, h, hv_eq⟩ := hvars_edge v hv
          subst hv_eq
          exact canonicalAssignment_edge n σ vars k auxOffset i j h
        · rw [CNF.eval, List.all_append, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
          constructor
          · intro clause hclause
            unfold seqCounterBaseClauses at hclause
            have hvars_size_pos : vars.toArray.size ≠ 0 := Nat.pos_iff_ne_zero.mp hvars_pos
            have hk_ne_zero : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk_pos
            simp only [hvars_size_pos, hk_ne_zero, or_self, ↓reduceIte] at hclause
            let σ' := canonicalAssignment n σ vars k auxOffset
            have hCanon : ∀ row col, row < vars.length → col < k →
                σ' (getCounterVar n vars.toArray k auxOffset row col)
                = canonicalCounterValue xs row col := fun row col hrow hcol =>
              canonical_counter_value σ vars k auxOffset hk_pos row col hrow hcol hvars_edge
            have hEdge : ∀ i : Nat, i + 1 < vars.length →
                σ' vars.toArray[i + 1]! = σ vars.toArray[i + 1]! := fun i hi => by
              have hmem : vars.toArray[i + 1]! ∈ vars := by
                have hsize : i + 1 < vars.toArray.size := by simp [hi]
                simp only [getElem!_def, Array.getElem?_eq_getElem hsize]
                exact List.getElem_mem (by simp [hi])
              obtain ⟨a, b, h, heq⟩ := hvars_edge _ hmem
              simp only [getElem!_def] at heq ⊢
              have hsize : i + 1 < vars.toArray.size := by simp [hi]
              simp only [Array.getElem?_eq_getElem hsize] at heq ⊢
              rw [heq]
              exact canonicalAssignment_edge n σ vars k auxOffset a b h
            rcases List.mem_append.mp hclause with hinit | htransfer
            · simp only [List.mem_map, List.mem_range] at hinit
              obtain ⟨j, hj_range, hclause_eq⟩ := hinit
              subst hclause_eq
              simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
                         Literal.eval, Literal.neg]
              simp only [canonicalAssignment]
              have hidx : auxOffset + (j + 1) - 1 = auxOffset + j := by omega
              simp only [hidx]
              have h_not_small : ¬(auxOffset + j < auxOffset) := by omega
              have h_in_row0 : auxOffset + j < auxOffset + k - 1 := by omega
              simp only [h_not_small, h_in_row0, ↓reduceIte]
              have hcol_eq : auxOffset + j - auxOffset + 1 = j + 1 := by omega
              simp only [hcol_eq]
              simp only [canonicalCounterValue]
              have h1 := countTruePrefix_le_succ xs 0
              simp only [Nat.zero_add] at h1
              have hlt : countTruePrefix xs 0 < j + 1 + 1 := by omega
              simp
              exact hlt
            · simp only [List.mem_flatMap, List.mem_range] at htransfer
              obtain ⟨i, hi_range, hclause_in_transfer⟩ := htransfer
              have hsize_eq : vars.toArray.size = vars.length := by simp
              have hi : i + 1 < vars.length := by rw [← hsize_eq]; omega
              have hi' : i < vars.length := Nat.lt_of_succ_lt hi
              simp only [List.mem_append, List.mem_flatMap,
                         List.mem_range, List.mem_cons] at hclause_in_transfer
              rcases hclause_in_transfer with hc1 | hj_clauses
              · simp only [List.mem_nil_iff, or_false] at hc1
                subst hc1
                simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
                           Literal.eval, Literal.neg, Literal.pos, Bool.or_eq_true,
                           beq_iff_eq]
                by_cases hxi : σ' vars.toArray[i + 1]! = true
                · right
                  have hcount_ge_one : countTruePrefix xs (i + 1) ≥ 1 := by
                    rw [hEdge i hi] at hxi
                    have hxi_xs : xs[i + 1]! = true := by
                      simp only [xs, getElem!_def, List.getElem?_map]
                      have hsize : i + 1 < vars.toArray.size := by simp [hi]
                      simp only [List.getElem?_eq_getElem hi, Option.map_some]
                      simp only [getElem!_def, Array.getElem?_eq_getElem hsize] at hxi
                      rw [List.getElem_toArray] at hxi
                      exact hxi
                    have hxs_len : xs.length = vars.length := by simp [xs]
                    have hi_xs : i + 1 < xs.length := by simp [hxs_len, hi]
                    exact countTruePrefix_ge_one_of_true xs i hi_xs hxi_xs
                  rw [← getCounterVar_eq_getCounterVarAux]
                  have hcanon_result := hCanon (i + 1) 0 hi (by omega : 0 < k)
                  simp only [σ'] at hcanon_result ⊢
                  rw [hcanon_result]
                  unfold canonicalCounterValue
                  simp only [decide_eq_true_iff]
                  exact hcount_ge_one
                · left
                  exact Bool.eq_false_iff.mpr hxi
              · obtain ⟨j, hj_range, hclause_in_j⟩ := hj_clauses
                have hj : j < k := hj_range
                simp only [List.mem_nil_iff, or_false] at hclause_in_j
                rcases hclause_in_j with (hc2 | hc3) | hinc
                · subst hc2
                  simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
                             Literal.eval, Literal.neg, Literal.pos, Bool.or_eq_true,
                             beq_iff_eq]
                  by_cases hs_prev : σ' (getCounterVar n vars.toArray k auxOffset i j) = true
                  · right
                    rw [hCanon i j hi' hj] at hs_prev
                    unfold canonicalCounterValue at hs_prev
                    simp only [decide_eq_true_iff] at hs_prev
                    have hxs_len : xs.length = vars.length := by simp [xs]
                    have hi_xs : i + 1 < xs.length := by simp [hxs_len, hi]
                    have hmono := countTruePrefix_mono xs i hi_xs
                    have hcount_succ : countTruePrefix xs (i + 1) ≥ j + 1 := Nat.le_trans hs_prev hmono
                    have hcanon_result := hCanon (i + 1) j hi hj
                    simp only [σ'] at hcanon_result ⊢
                    rw [← getCounterVar_eq_getCounterVarAux, hcanon_result]
                    unfold canonicalCounterValue
                    simp only [decide_eq_true_iff]
                    exact hcount_succ
                  · left
                    exact Bool.eq_false_iff.mpr hs_prev
                · subst hc3
                  simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
                             Literal.eval, Literal.neg, Literal.pos, Bool.or_eq_true,
                             beq_iff_eq]
                  by_cases hs_curr : σ' (getCounterVar n vars.toArray k auxOffset (i + 1) j) = true
                  · -- s[i+1,j] = true, need s[i,j] = true or x_{i+1} = true
                    rw [hCanon (i + 1) j hi hj] at hs_curr
                    unfold canonicalCounterValue at hs_curr
                    simp only [decide_eq_true_iff] at hs_curr
                    by_cases hxi : σ' vars.toArray[i + 1]! = true
                    · right; left; exact hxi
                    · left
                      have hxi_false := Bool.eq_false_iff.mpr hxi
                      rw [hEdge i hi] at hxi_false
                      have hxi_xs : xs[i + 1]! = false := by
                        simp only [xs, getElem!_def, List.getElem?_map]
                        have hsize : i + 1 < vars.toArray.size := by simp [hi]
                        simp only [getElem!_def, Array.getElem?_eq_getElem hsize] at hxi_false
                        simp only [List.getElem?_eq_getElem hi, Option.map_some]
                        have heq : vars[i + 1] = vars.toArray[i + 1] :=
                          (List.getElem_toArray (xs := vars) (i := i + 1) hsize).symm
                        rw [heq]
                        exact hxi_false
                      have hxs_len : xs.length = vars.length := by simp [xs]
                      have hi_xs : i + 1 < xs.length := by simp [hxs_len, hi]
                      have hcount_eq_i := countTruePrefix_ge_of_succ_false xs i j hi_xs hs_curr hxi_xs
                      have hcanon_result := hCanon i j hi' hj
                      simp only [σ'] at hcanon_result ⊢
                      rw [← getCounterVar_eq_getCounterVarAux, hcanon_result]
                      unfold canonicalCounterValue
                      simp only [decide_eq_true_iff]
                      exact hcount_eq_i
                  · right; right
                    exact Bool.eq_false_iff.mpr hs_curr
                · by_cases hj_lt : j < k - 1
                  · simp only [hj_lt, ↓reduceIte, List.mem_cons] at hinc
                    rcases hinc with hc4 | hc5
                    · subst hc4
                      simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
                                 Literal.eval, Literal.neg, Literal.pos, Bool.or_eq_true,
                                 beq_iff_eq]
                      by_cases hs_prev : σ' (getCounterVar n vars.toArray k auxOffset i j) = true
                      · by_cases hxi : σ' vars.toArray[i + 1]! = true
                        · right; right
                          rw [hCanon i j hi' hj] at hs_prev
                          unfold canonicalCounterValue at hs_prev
                          simp only [decide_eq_true_iff] at hs_prev
                          rw [hEdge i hi] at hxi
                          have hxi_xs : xs[i + 1]! = true := by
                            simp only [xs, getElem!_def, List.getElem?_map]
                            have hsize : i + 1 < vars.toArray.size := by simp [hi]
                            simp only [getElem!_def, Array.getElem?_eq_getElem hsize] at hxi
                            simp only [List.getElem?_eq_getElem hi, Option.map_some]
                            have heq : vars[i + 1] = vars.toArray[i + 1] :=
                              (List.getElem_toArray (xs := vars) (i := i + 1) hsize).symm
                            rw [heq]; exact hxi
                          have hxs_len : xs.length = vars.length := by simp [xs]
                          have hi_xs : i + 1 < xs.length := by simp [hxs_len, hi]
                          have hcount_succ : countTruePrefix xs (i + 1) ≥ j + 1 + 1 := by
                            rw [countTruePrefix_succ xs i hi_xs, hxi_xs]
                            simp only [↓reduceIte]; omega
                          have hj1 : j + 1 < k := Nat.add_lt_of_lt_sub hj_lt
                          have hcanon_result := hCanon (i + 1) (j + 1) hi hj1
                          simp only [σ'] at hcanon_result ⊢
                          rw [← getCounterVar_eq_getCounterVarAux, hcanon_result]
                          unfold canonicalCounterValue
                          simp only [decide_eq_true_iff]
                          exact hcount_succ
                        · right; left
                          exact Bool.eq_false_iff.mpr hxi
                      · left
                        exact Bool.eq_false_iff.mpr hs_prev
                    · simp only [List.mem_nil_iff, or_false] at hc5
                      subst hc5
                      simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
                                 Literal.eval, Literal.neg, Literal.pos, Bool.or_eq_true,
                                 beq_iff_eq]
                      by_cases hs_prev : σ' (getCounterVar n vars.toArray k auxOffset i j) = true
                      · left; exact hs_prev
                      · right
                        have hs_prev_false := Bool.eq_false_iff.mpr hs_prev
                        rw [hCanon i j hi' hj] at hs_prev_false
                        unfold canonicalCounterValue at hs_prev_false
                        simp only [decide_eq_false_iff_not] at hs_prev_false
                        have hcount_prev_lt : countTruePrefix xs i < j + 1 := Nat.lt_of_not_le hs_prev_false
                        have hxs_len : xs.length = vars.length := by simp [xs]
                        have hi_xs : i + 1 < xs.length := by simp [hxs_len, hi]
                        have hmono := countTruePrefix_succ_le xs i hi_xs
                        have hcount_lt : countTruePrefix xs (i + 1) < j + 1 + 1 := by omega
                        have hj1 : j + 1 < k := Nat.add_lt_of_lt_sub hj_lt
                        have hcanon_result := hCanon (i + 1) (j + 1) hi hj1
                        simp only [σ'] at hcanon_result ⊢
                        rw [← getCounterVar_eq_getCounterVarAux, hcanon_result]
                        unfold canonicalCounterValue
                        simp only [decide_eq_false_iff_not]
                        exact Nat.not_le.mpr hcount_lt
                  · simp only [hj_lt, ↓reduceIte, List.not_mem_nil] at hinc
          · intro clause hclause
            simp only [List.mem_singleton] at hclause
            subst hclause
            simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
                       Literal.eval, Literal.pos, beq_iff_eq]
            have hlast_row : vars.length - 1 < vars.length := Nat.sub_lt hvars_pos Nat.one_pos
            have hk1_lt : k - 1 < k := Nat.sub_lt hk_pos Nat.one_pos
            have hfinalCV_eq : PropVar.aux (auxOffset + (k - 1) + (vars.length - 2) * k + (k - 1)) =
                getCounterVar n vars.toArray k auxOffset (vars.length - 1) (k - 1) := by
              unfold getCounterVar
              have hlast_ne_zero : vars.length - 1 ≠ 0 := by omega
              simp only [hlast_ne_zero, ↓reduceIte]
              congr 1
            rw [hfinalCV_eq]
            have hcanon := canonical_counter_value σ vars k auxOffset hk_pos
              (vars.length - 1) (k - 1) hlast_row hk1_lt hvars_edge
            rw [hcanon]
            simp only [canonicalCounterValue, decide_eq_true_iff]
            have hxs_len : xs.length = vars.length := List.length_map ..
            have hxs_pos : xs.length > 0 := by rw [hxs_len]; exact hvars_pos
            have hlast := countTruePrefix_last xs hxs_pos
            simp only [xs, hxs_len] at hlast
            rw [← hlast]
            have hk_sub : k - 1 + 1 = k := Nat.sub_add_cancel hk_pos
            omega

/-! ## Combined Correctness for encodeAtLeastK -/

/-- Combined correctness for encodeAtLeastK: enforces at least k variables are true.
    Note: This does NOT enforce an upper bound - use encodeExactlyK for "exactly k". -/
theorem encodeAtLeastK_correct {n : Nat} (vars : List (PropVar n)) (k auxOffset : Nat)
    (hvars_edge : ∀ v ∈ vars, ∃ i j h, v = .edge i j h) :
    ∀ σ : Assignment n,
      (∃ σ', (∀ v ∈ vars, σ' v = σ v) ∧
             CNF.eval σ' (encodeAtLeastK n vars k auxOffset).1 = true) ↔
      (vars.map σ).countP id ≥ k := by
  intro σ
  constructor
  · -- Forward: satisfiability implies count ≥ k
    intro ⟨σ', hext, hsat⟩
    have hge := encodeAtLeastK_sound σ' vars k auxOffset hsat
    have heq : (vars.map σ').countP id = (vars.map σ).countP id := by
      congr 1
      exact List.map_congr_left hext
    rw [heq] at hge
    exact hge
  · -- Backward: count ≥ k implies satisfiability
    intro hcount
    have ⟨σ', hext, hsat⟩ := encodeAtLeastK_complete σ vars k auxOffset hcount hvars_edge
    exact ⟨σ', hext, hsat⟩


end LeanSMS.Encode
