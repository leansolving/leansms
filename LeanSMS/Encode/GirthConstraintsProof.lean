/-
  LeanSMS - Girth Constraint Correctness Proofs
  Soundness and completeness for girth encoding

  This module contains proofs that:
  - encodeCkFree correctly encodes NoCycleOfLength semantics
  - encodeMinGirth correctly encodes GirthAtLeast semantics
  - encodeMinGirthCompact is equivalent to encodeMinGirth
-/

import LeanSMS.Encode.GirthConstraints
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.List.Duplicate
import Mathlib.Tactic.Ring
import Mathlib.Data.List.TakeWhile

namespace LeanSMS.Encode

open LeanSMS

/-! ## Helper Lemmas -/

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

/-- Convert edge truth to adjacency in PropGraph -/
lemma PropGraph_adj_of_edge_true {n : Nat} (σ : Assignment n) {i j : Fin n} (hij : i < j)
    (htrue : σ (.edge i j hij) = true) :
    (PropGraph.fromAssignment σ).toSimpleGraph.Adj i j := by
  show (PropGraph.fromAssignment σ).edge i j = true
  simp only [PropGraph.fromAssignment, hij, ↓reduceDIte]
  exact htrue

/-- Extract edge truth from adjacency when we know i < j -/
lemma PropGraph_edge_true_of_adj {n : Nat} (σ : Assignment n) {i j : Fin n} (hij : i < j)
    (hadj : (PropGraph.fromAssignment σ).toSimpleGraph.Adj i j) :
    σ (.edge i j hij) = true := by
  rw [PropGraph_adj_iff_edge] at hadj
  simp only [hij, ↓reduceDIte] at hadj
  exact hadj

/-! ## Characterization of orderedKPermutations -/

/-- Any nodup k-list from available list is in orderedKPermutationsAux -/
lemma mem_orderedKPermutationsAux_of_nodup_length {n : Nat} (k : Nat)
    (available : List (Fin n)) (l : List (Fin n))
    (hlen : l.length = k) (hnodup : l.Nodup)
    (hsubset : ∀ x ∈ l, x ∈ available) (havail : available.Nodup) :
    l ∈ orderedKPermutationsAux k available := by
  induction k generalizing l available with
  | zero =>
    simp only [List.length_eq_zero_iff] at hlen
    subst hlen
    unfold orderedKPermutationsAux
    simp
  | succ k ih =>
    cases l with
    | nil => simp at hlen
    | cons v rest =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      unfold orderedKPermutationsAux
      simp only [List.mem_flatMap, List.mem_map]
      use v
      constructor
      · apply hsubset
        simp only [List.mem_cons, true_or]
      · use rest
        constructor
        · apply ih
          · exact hlen
          · exact (List.nodup_cons.mp hnodup).2
          · intro x hx
            simp only [List.mem_filter, ne_eq, decide_eq_true_eq]
            constructor
            · apply hsubset
              simp only [List.mem_cons, hx, or_true]
            · intro heq
              subst heq
              exact (List.nodup_cons.mp hnodup).1 hx
          · exact List.Nodup.filter _ havail
        · rfl

/-- Any nodup k-list from Fin n is in orderedKPermutations when k ≤ n -/
lemma mem_orderedKPermutations_of_nodup_length {n k : Nat} (l : List (Fin n))
    (hlen : l.length = k) (hnodup : l.Nodup) (hkn : k ≤ n) :
    l ∈ orderedKPermutations n k := by
  unfold orderedKPermutations
  split_ifs with hgt
  · omega
  · apply mem_orderedKPermutationsAux_of_nodup_length
    · exact hlen
    · exact hnodup
    · intro x _
      exact List.mem_finRange x
    · exact List.nodup_finRange n

/-! ## Properties of canonicalCycles -/

/-- All cycles in canonicalCycles have length k -/
lemma canonicalCycles_length {n k : Nat} {cycle : List (Fin n)}
    (hmem : cycle ∈ canonicalCycles n k) : cycle.length = k := by
  unfold canonicalCycles at hmem
  simp only [List.mem_filter] at hmem
  have ⟨hperm, _⟩ := hmem
  exact orderedKPermutations_length hperm

/-- All cycles in canonicalCycles have no duplicates -/
lemma canonicalCycles_nodup {n k : Nat} {cycle : List (Fin n)}
    (hmem : cycle ∈ canonicalCycles n k) : cycle.Nodup := by
  unfold canonicalCycles at hmem
  simp only [List.mem_filter] at hmem
  have ⟨hperm, _⟩ := hmem
  exact orderedKPermutations_nodup hperm

/-- Cycles in canonicalCycles have at least 3 elements when k ≥ 3 -/
lemma canonicalCycles_length_ge {n k : Nat} {cycle : List (Fin n)}
    (hmem : cycle ∈ canonicalCycles n k) (hk : 3 ≤ k) : 3 ≤ cycle.length := by
  have h := canonicalCycles_length hmem
  omega

/-! ## Edge Distinctness in Cycles -/

/-- Elements of l.zip l.tail have distinct components when l is nodup -/
lemma zip_tail_distinct {α : Type*} [DecidableEq α] (l : List α) (hnodup : l.Nodup)
    (a b : α) (hab : (a, b) ∈ l.zip l.tail) : a ≠ b := by
  induction l with
  | nil => simp at hab
  | cons x xs ih =>
    cases xs with
    | nil => simp at hab
    | cons y ys =>
      simp only [List.zip_cons_cons, List.tail_cons, List.mem_cons] at hab
      rcases hab with ⟨rfl, rfl⟩ | hab
      · intro heq
        rw [List.nodup_cons] at hnodup
        subst heq
        exact hnodup.1 List.mem_cons_self
      · have hnodup' : (y :: ys).Nodup := by
          rw [List.nodup_cons] at hnodup
          exact hnodup.2
        exact ih hnodup' hab


/-- Edges in cycleEdges have distinct endpoints when cycle is nodup with length ≥ 2 -/
lemma cycleEdges_distinct {n : Nat} (cycle : List (Fin n)) (hnodup : cycle.Nodup)
    (hlen : 2 ≤ cycle.length) (e : Fin n × Fin n) (he : e ∈ cycleEdges cycle) : e.1 ≠ e.2 := by
  unfold cycleEdges at he
  match cycle with
  | [] => simp at hlen
  | [_] => simp at hlen
  | first :: second :: tail =>
    simp only [List.zip_cons_cons, List.cons_append, List.mem_cons, List.mem_append] at he
    rcases he with ⟨rfl, rfl⟩ | he_path | he_closing
    · -- e = (first, second)
      intro heq
      simp only at heq
      have hnodup' := List.nodup_cons.mp hnodup
      have hmem : first ∈ second :: tail := by subst heq; exact List.mem_cons_self
      exact hnodup'.1 hmem
    · -- e in path edges
      have hnodup' : (second :: tail).Nodup := (List.nodup_cons.mp hnodup).2
      exact zip_tail_distinct (second :: tail) hnodup' e.1 e.2 he_path
    · -- e is closing edge (last, first)
      simp only [List.getLast?, Option.getD_some, List.mem_nil_iff,
                 or_false] at he_closing
      rw [he_closing]
      simp only [ne_eq]
      have hnodup' := List.nodup_cons.mp hnodup
      have htail_len : 1 ≤ (second :: tail).length := by simp
      intro heq
      have hlast_mem := List.getLast_mem (List.ne_nil_of_length_pos htail_len)
      rw [heq] at hlast_mem
      exact hnodup'.1 hlast_mem

/-! ## CNF Concatenation Lemmas -/

/-- Appending two satisfied CNFs gives a satisfied CNF -/
lemma CNF_eval_append_true {α : Type*} (a : α → Bool) (f1 f2 : CNF α)
    (h1 : CNF.eval a f1 = true) (h2 : CNF.eval a f2 = true) :
    CNF.eval a (f1 ++ f2) = true := by
  simp only [CNF.eval] at h1 h2 ⊢
  simp only [List.all_append]
  rw [h1, h2]; rfl

/-- Folding append over satisfied CNFs gives a satisfied CNF -/
lemma CNF_eval_foldl_append_true {α : Type*} (a : α → Bool) (fs : List (CNF α))
    (init : CNF α) (hinit : CNF.eval a init = true)
    (hall : ∀ f ∈ fs, CNF.eval a f = true) :
    CNF.eval a (fs.foldl (· ++ ·) init) = true := by
  induction fs generalizing init with
  | nil => simp; exact hinit
  | cons f fs ih =>
    simp only [List.foldl_cons]
    apply ih
    · simp only [CNF.eval, List.all_append] at hinit ⊢
      have hf := hall f (by simp)
      simp only [CNF.eval] at hf
      rw [hinit, hf]; rfl
    · intro f' hf'
      exact hall f' (by simp [hf'])

/-- If appended CNF is satisfied, each component is satisfied -/
lemma CNF_eval_append_left {α : Type*} (a : α → Bool) (f1 f2 : CNF α)
    (hsat : CNF.eval a (f1 ++ f2) = true) : CNF.eval a f1 = true := by
  simp only [CNF.eval, List.all_append] at hsat
  exact Bool.and_eq_true_iff.mp hsat |>.1

lemma CNF_eval_append_right {α : Type*} (a : α → Bool) (f1 f2 : CNF α)
    (hsat : CNF.eval a (f1 ++ f2) = true) : CNF.eval a f2 = true := by
  simp only [CNF.eval, List.all_append] at hsat
  exact Bool.and_eq_true_iff.mp hsat |>.2

/-- If foldl append result is satisfied, each component is satisfied -/
lemma CNF_eval_foldl_append_member {α : Type*} (a : α → Bool) (fs : List (CNF α))
    (init : CNF α) (hsat : CNF.eval a (fs.foldl (· ++ ·) init) = true)
    (f : CNF α) (hf : f ∈ fs) : CNF.eval a f = true := by
  induction fs generalizing init with
  | nil => simp at hf
  | cons g gs ih =>
    simp only [List.foldl_cons] at hsat
    simp only [List.mem_cons] at hf
    rcases hf with rfl | hf_gs
    · -- f = g, need to show CNF.eval a g = true from foldl (init ++ g) gs satisfied
      have hfoldl_implies_init : ∀ (acc : CNF α) (rest : List (CNF α)),
          CNF.eval a (rest.foldl (· ++ ·) acc) = true → CNF.eval a acc = true := by
        intro acc rest hacc
        induction rest generalizing acc with
        | nil => exact hacc
        | cons h hs ih_rest =>
          simp only [List.foldl_cons] at hacc
          exact CNF_eval_append_left a acc h (ih_rest (acc ++ h) hacc)
      have hinit_g := hfoldl_implies_init (init ++ f) gs hsat
      exact CNF_eval_append_right a init f hinit_g
    · -- f ∈ gs
      exact ih (init ++ g) hsat hf_gs

/-! ## Key Bridge Lemma: Canonical cycles form walks -/

/-- Build a path from head to last given adjacency proofs for consecutive elements -/
def buildPathAux {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] :
    (l : List (Fin n)) → (hne : l ≠ []) →
    (hadj : ∀ i (hi : i + 1 < l.length), G.Adj (l.get ⟨i, Nat.lt_of_succ_lt hi⟩) (l.get ⟨i + 1, hi⟩)) →
    G.Walk (l.head hne) (l.getLast hne)
  | [v], _, _ => SimpleGraph.Walk.nil
  | v :: w :: rest, _, hadj => by
    have hne' : w :: rest ≠ [] := List.cons_ne_nil w rest
    have hadj' : ∀ i (hi : i + 1 < (w :: rest).length),
        G.Adj ((w :: rest).get ⟨i, Nat.lt_of_succ_lt hi⟩) ((w :: rest).get ⟨i + 1, hi⟩) := by
      intro i hi
      have hi' : (i + 1) + 1 < (v :: w :: rest).length := by simp only [List.length_cons] at hi ⊢; omega
      have := hadj (i + 1) hi'
      simp only [List.get_cons_succ] at this
      exact this
    have hvw : G.Adj v w := by
      have h01 : 0 + 1 < (v :: w :: rest).length := by simp
      have := hadj 0 h01
      simp at this
      exact this
    have walk_rest := buildPathAux (w :: rest) hne' hadj'
    simp only [List.head_cons, List.getLast_cons hne']
    exact SimpleGraph.Walk.cons hvw walk_rest

/-- Length of buildPathAux equals length of list minus 1 -/
theorem buildPathAux_length {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] :
    ∀ (l : List (Fin n)) (hne : l ≠ [])
    (hadj : ∀ i (hi : i + 1 < l.length), G.Adj (l.get ⟨i, Nat.lt_of_succ_lt hi⟩) (l.get ⟨i + 1, hi⟩)),
    (buildPathAux l hne hadj).length = l.length - 1
  | [v], _, _ => by simp [buildPathAux]
  | v :: w :: rest, hne, hadj => by
    have hne' : w :: rest ≠ [] := List.cons_ne_nil w rest
    have hadj' : ∀ i (hi : i + 1 < (w :: rest).length),
        G.Adj ((w :: rest).get ⟨i, Nat.lt_of_succ_lt hi⟩) ((w :: rest).get ⟨i + 1, hi⟩) := by
      intro i hi
      have hi' : (i + 1) + 1 < (v :: w :: rest).length := by simp only [List.length_cons] at hi ⊢; omega
      have := hadj (i + 1) hi'
      simp only [List.get_cons_succ] at this
      exact this
    have ih := buildPathAux_length (w :: rest) hne' hadj'
    have hunfold : buildPathAux (v :: w :: rest) hne hadj =
        SimpleGraph.Walk.cons (by
          have h01 : 0 + 1 < (v :: w :: rest).length := by simp
          have := hadj 0 h01
          simp at this
          exact this) (buildPathAux (w :: rest) hne' hadj') := by
      simp only [buildPathAux]; congr
    rw [hunfold, SimpleGraph.Walk.length_cons, ih]
    simp only [List.length_cons]; omega

/-- Build a cycle: path from head to last, plus closing edge back to head -/
def buildCycle {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (l : List (Fin n)) (hne : l ≠ [])
    (hadj_path : ∀ i (hi : i + 1 < l.length), G.Adj (l.get ⟨i, Nat.lt_of_succ_lt hi⟩) (l.get ⟨i + 1, hi⟩))
    (hadj_close : G.Adj (l.getLast hne) (l.head hne)) :
    G.Walk (l.head hne) (l.head hne) :=
  (buildPathAux l hne hadj_path).concat hadj_close

/-- Length of buildCycle equals length of list -/
theorem buildCycle_length {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (l : List (Fin n)) (hne : l ≠ []) (hlen : 2 ≤ l.length)
    (hadj_path : ∀ i (hi : i + 1 < l.length), G.Adj (l.get ⟨i, Nat.lt_of_succ_lt hi⟩) (l.get ⟨i + 1, hi⟩))
    (hadj_close : G.Adj (l.getLast hne) (l.head hne)) :
    (buildCycle l hne hadj_path hadj_close).length = l.length := by
  unfold buildCycle
  rw [SimpleGraph.Walk.length_concat, buildPathAux_length]
  omega

/-- Support of buildPathAux equals the input list -/
theorem buildPathAux_support {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] :
    ∀ (l : List (Fin n)) (hne : l ≠ [])
    (hadj : ∀ i (hi : i + 1 < l.length), G.Adj (l.get ⟨i, Nat.lt_of_succ_lt hi⟩) (l.get ⟨i + 1, hi⟩)),
    (buildPathAux l hne hadj).support = l
  | [x], _, _ => by simp [buildPathAux, SimpleGraph.Walk.support_nil]
  | x :: y :: rest, hne, hadj => by
    have hne' : y :: rest ≠ [] := List.cons_ne_nil y rest
    have hadj' : ∀ i (hi : i + 1 < (y :: rest).length),
        G.Adj ((y :: rest).get ⟨i, Nat.lt_of_succ_lt hi⟩) ((y :: rest).get ⟨i + 1, hi⟩) := by
      intro i hi
      have hi' : (i + 1) + 1 < (x :: y :: rest).length := by simp only [List.length_cons] at hi ⊢; omega
      exact hadj (i + 1) hi'
    have ih := buildPathAux_support (y :: rest) hne' hadj'
    have hunfold : buildPathAux (x :: y :: rest) hne hadj =
        SimpleGraph.Walk.cons (by
          have h01 : 0 + 1 < (x :: y :: rest).length := by simp
          have := hadj 0 h01
          simp at this
          exact this) (buildPathAux (y :: rest) hne' hadj') := by
      simp only [buildPathAux]; congr
    rw [hunfold, SimpleGraph.Walk.support_cons, ih]
    simp [List.head_cons]

/-- Support of buildCycle equals cycle ++ [cycle.head] -/
theorem buildCycle_support {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (l : List (Fin n)) (hne : l ≠ [])
    (hadj_path : ∀ i (hi : i + 1 < l.length), G.Adj (l.get ⟨i, Nat.lt_of_succ_lt hi⟩) (l.get ⟨i + 1, hi⟩))
    (hadj_close : G.Adj (l.getLast hne) (l.head hne)) :
    (buildCycle l hne hadj_path hadj_close).support = l ++ [l.head hne] := by
  unfold buildCycle
  rw [SimpleGraph.Walk.support_concat, buildPathAux_support, List.concat_eq_append]

/-- All vertices appearing in edges of buildPathAux come from the input list -/
lemma buildPathAux_edges_mem {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] :
    ∀ (l : List (Fin n)) (hne : l ≠ [])
    (hadj : ∀ i (hi : i + 1 < l.length), G.Adj (l.get ⟨i, Nat.lt_of_succ_lt hi⟩) (l.get ⟨i + 1, hi⟩))
    (e : Sym2 (Fin n)) (he : e ∈ (buildPathAux l hne hadj).edges),
    ∀ v, v ∈ e → v ∈ l
  | [x], _, _, e, he => by simp [buildPathAux] at he
  | x :: y :: rest, hne, hadj, e, he => by
    have hne' : y :: rest ≠ [] := List.cons_ne_nil y rest
    have hadj' : ∀ i (hi : i + 1 < (y :: rest).length),
        G.Adj ((y :: rest).get ⟨i, Nat.lt_of_succ_lt hi⟩) ((y :: rest).get ⟨i + 1, hi⟩) := by
      intro i hi
      have hi' : (i + 1) + 1 < (x :: y :: rest).length := by simp only [List.length_cons] at hi ⊢; omega
      exact hadj (i + 1) hi'
    have hedges : (buildPathAux (x :: y :: rest) hne hadj).edges =
        s(x, y) :: (buildPathAux (y :: rest) hne' hadj').edges := by
      simp only [buildPathAux]
      rfl
    rw [hedges] at he
    simp only [List.mem_cons] at he
    rcases he with rfl | he_rest
    · -- e = s(x, y)
      intro v hv
      rw [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · exact List.Mem.head (y :: rest)
      · exact List.Mem.tail x (List.Mem.head rest)
    · -- e ∈ (buildPathAux (y :: rest)).edges
      intro v hv
      have := buildPathAux_edges_mem (y :: rest) hne' hadj' e he_rest v hv
      exact List.Mem.tail x this

/-- buildPathAux produces a trail when the input list is nodup -/
theorem buildPathAux_isTrail {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] :
    ∀ (l : List (Fin n)) (hnodup : l.Nodup) (hne : l ≠ [])
    (hadj : ∀ i (hi : i + 1 < l.length), G.Adj (l.get ⟨i, Nat.lt_of_succ_lt hi⟩) (l.get ⟨i + 1, hi⟩)),
    (buildPathAux l hne hadj).IsTrail
  | [x], _, _, _ => SimpleGraph.Walk.IsTrail.nil
  | x :: y :: rest, hnodup, hne, hadj => by
    have hne' : y :: rest ≠ [] := List.cons_ne_nil y rest
    have hnodup' : (y :: rest).Nodup := (List.nodup_cons.mp hnodup).2
    have hadj' : ∀ i (hi : i + 1 < (y :: rest).length),
        G.Adj ((y :: rest).get ⟨i, Nat.lt_of_succ_lt hi⟩) ((y :: rest).get ⟨i + 1, hi⟩) := by
      intro i hi
      have hi' : (i + 1) + 1 < (x :: y :: rest).length := by simp only [List.length_cons] at hi ⊢; omega
      exact hadj (i + 1) hi'
    have ih_trail := buildPathAux_isTrail (y :: rest) hnodup' hne' hadj'
    rw [SimpleGraph.Walk.isTrail_def]
    have hedges : (buildPathAux (x :: y :: rest) hne hadj).edges =
        s(x, y) :: (buildPathAux (y :: rest) hne' hadj').edges := by
      simp only [buildPathAux]
      rfl
    rw [hedges, List.nodup_cons]
    constructor
    · -- s(x, y) ∉ (buildPathAux (y :: rest)).edges
      intro hmem
      have hx_not_in : x ∉ (y :: rest) := (List.nodup_cons.mp hnodup).1
      have hx_in_e : x ∈ s(x, y) := by rw [Sym2.mem_iff]; left; rfl
      have := buildPathAux_edges_mem (y :: rest) hne' hadj' s(x, y) hmem x hx_in_e
      exact hx_not_in this
    · -- (buildPathAux (y :: rest)).edges.Nodup
      rw [← SimpleGraph.Walk.isTrail_def]
      exact ih_trail

/-- Edges of buildPathAux are consecutive pairs from the list -/
lemma buildPathAux_edges_consecutive {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] :
    ∀ (l : List (Fin n)) (hne : l ≠ [])
    (hadj : ∀ i (hi : i + 1 < l.length), G.Adj (l.get ⟨i, Nat.lt_of_succ_lt hi⟩) (l.get ⟨i + 1, hi⟩))
    (e : Sym2 (Fin n)) (he : e ∈ (buildPathAux l hne hadj).edges),
    ∃ i, ∃ hi : i + 1 < l.length, e = s(l.get ⟨i, Nat.lt_of_succ_lt hi⟩, l.get ⟨i + 1, hi⟩)
  | [x], _, _, e, he => by simp [buildPathAux] at he
  | x :: y :: rest, hne, hadj, e, he => by
    have hne' : y :: rest ≠ [] := List.cons_ne_nil y rest
    have hadj' : ∀ i (hi : i + 1 < (y :: rest).length),
        G.Adj ((y :: rest).get ⟨i, Nat.lt_of_succ_lt hi⟩) ((y :: rest).get ⟨i + 1, hi⟩) := by
      intro i hi
      have hi' : (i + 1) + 1 < (x :: y :: rest).length := by simp only [List.length_cons] at hi ⊢; omega
      exact hadj (i + 1) hi'
    have hedges_eq : (buildPathAux (x :: y :: rest) hne hadj).edges =
        s(x, y) :: (buildPathAux (y :: rest) hne' hadj').edges := by
      simp only [buildPathAux]; rfl
    rw [hedges_eq] at he
    simp only [List.mem_cons] at he
    rcases he with rfl | he_rest
    · -- e = s(x, y) = s(l[0], l[1])
      use 0, (by simp : 0 + 1 < (x :: y :: rest).length)
      simp [List.get]
    · -- e ∈ tail edges
      have ⟨i, hi, heq⟩ := buildPathAux_edges_consecutive (y :: rest) hne' hadj' e he_rest
      use i + 1, (by simp only [List.length_cons] at hi ⊢; omega)
      simp only [List.get_cons_succ, heq]

/-- For a nodup list with length ≥ 3, the closing edge s(last, head) is not a consecutive pair edge -/
lemma closing_edge_not_consecutive {α : Type*} [DecidableEq α] (l : List α)
    (hnodup : l.Nodup) (hne : l ≠ []) (hlen : 3 ≤ l.length) :
    ∀ i (hi : i + 1 < l.length),
      s(l.getLast hne, l.head hne) ≠ s(l.get ⟨i, Nat.lt_of_succ_lt hi⟩, l.get ⟨i + 1, hi⟩) := by
  intro i hi hcontra
  rw [Sym2.eq_iff] at hcontra
  have hk1 : l.length - 1 < l.length := Nat.sub_lt (by omega : 0 < l.length) Nat.one_pos
  have h0 : 0 < l.length := by omega
  have hi_bound : i < l.length := Nat.lt_of_succ_lt hi
  have hlast : l.getLast hne = l.get ⟨l.length - 1, hk1⟩ := by simp [List.getLast_eq_getElem]
  have hhead : l.head hne = l.get ⟨0, h0⟩ := by simp [List.head_eq_getElem]
  rw [hlast, hhead] at hcontra
  rcases hcontra with ⟨heq1, heq2⟩ | ⟨heq1, heq2⟩
  · -- l[k-1] = l[i] and l[0] = l[i+1]
    have hidx : 0 ≠ i + 1 := by omega
    have hget_ne := List.Nodup.get_inj_iff hnodup |>.mp heq2
    simp only [Fin.mk.injEq] at hget_ne
    exact hidx hget_ne
  · -- l[k-1] = l[i+1] and l[0] = l[i]
    have hget_eq_i := List.Nodup.get_inj_iff hnodup |>.mp heq2
    simp only [Fin.mk.injEq] at hget_eq_i
    subst hget_eq_i  -- Now i = 0
    have hget_eq_k1 := List.Nodup.get_inj_iff hnodup |>.mp heq1
    simp only [Fin.mk.injEq] at hget_eq_k1
    omega

/-- A canonical cycle with all edges present forms a valid k-cycle Walk -/
lemma canonicalCycles_forms_walk {n k : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {cycle : List (Fin n)} (hmem : cycle ∈ canonicalCycles n k) (hk : 3 ≤ k)
    (hedges : ∀ e ∈ cycleEdges cycle, G.Adj e.1 e.2) :
    ∃ (v : Fin n) (w : G.Walk v v), w.IsCycle ∧ w.length = k := by
  have hlen := canonicalCycles_length hmem
  have hnodup := canonicalCycles_nodup hmem
  have hne : cycle ≠ [] := by
    intro heq; rw [heq] at hlen; simp at hlen; omega
  have hlen_ge : 2 ≤ cycle.length := by omega
  have hadj_path : ∀ i (hi : i + 1 < cycle.length),
      G.Adj (cycle.get ⟨i, Nat.lt_of_succ_lt hi⟩) (cycle.get ⟨i + 1, hi⟩) := by
    intro i hi
    have hedge : (cycle.get ⟨i, Nat.lt_of_succ_lt hi⟩, cycle.get ⟨i + 1, hi⟩) ∈ cycleEdges cycle := by
      unfold cycleEdges
      match cycle with
      | [] => simp at hne
      | [_] => simp at hi
      | first :: second :: rest =>
        simp only [List.zip_cons_cons, List.cons_append, List.mem_cons, List.mem_append,
                   Prod.mk.injEq]
        cases i with
        | zero =>
          left
          simp only [List.get_cons_succ]
          constructor <;> rfl
        | succ j =>
          right; left
          simp only [List.get_cons_succ] at *
          have hj_rest : j < rest.length := by simp only [List.length_cons] at hi ⊢; omega
          have hj_succ : j + 1 < (second :: rest).length := by simp only [List.length_cons]; omega
          rw [List.mem_iff_getElem]
          have hzip_len : j < ((second :: rest).zip rest).length := by
            rw [List.length_zip]
            simp only [List.length_cons]
            exact Nat.lt_min.mpr ⟨by omega, hj_rest⟩
          use j, hzip_len
          simp only [List.getElem_zip]
          simp only [List.get_eq_getElem]
    exact hedges _ hedge
  have hadj_close : G.Adj (cycle.getLast hne) (cycle.head hne) := by
    have hclose : (cycle.getLast hne, cycle.head hne) ∈ cycleEdges cycle := by
      unfold cycleEdges
      match cycle with
      | [] => exact absurd rfl hne
      | [_] => simp at hlen_ge
      | first :: second :: rest =>
        simp only [List.mem_append, List.mem_singleton]
        right
        simp only [List.getLast?, Option.getD_some, List.head_cons, List.getLast_cons
                   (List.cons_ne_nil second rest)]
    exact hedges _ hclose
  use cycle.head hne
  use buildCycle cycle hne hadj_path hadj_close
  constructor
  · -- Show it's a cycle
    constructor
    · -- IsCircuit: ne_nil and IsTrail
      constructor
      · -- IsTrail: edges.Nodup
        rw [SimpleGraph.Walk.isTrail_def]
        unfold buildCycle
        rw [SimpleGraph.Walk.edges_concat, List.nodup_concat]
        constructor
        · -- s(getLast, head) ∉ buildPathAux.edges
          intro hclose_in
          have hk_ge : 3 ≤ cycle.length := by omega
          have hclose := hclose_in
          have hedge_mem := buildPathAux_edges_mem cycle hne hadj_path
              s(cycle.getLast hne, cycle.head hne) hclose
          have hne_endpoints : cycle.getLast hne ≠ cycle.head hne := by
            intro heq
            have hhead_eq := List.head_eq_getElem hne
            have hlast_eq := List.getLast_eq_getElem hne
            rw [hlast_eq, hhead_eq] at heq
            have h0 : 0 < cycle.length := by cases cycle with | nil => exact absurd rfl hne | cons _ _ => simp
            have hk1 : cycle.length - 1 < cycle.length := Nat.sub_lt h0 Nat.one_pos
            have hne_idx : 0 ≠ cycle.length - 1 := by omega
            have hget_eq := List.Nodup.getElem_inj_iff hnodup |>.mp heq
            omega
          have hnot_consec : ¬(cycle.length - 1 = 0 + 1 ∧ cycle.length - 1 > 0) ∧
              ¬(0 = cycle.length - 1 - 1 ∧ 0 < cycle.length - 1) := by
            constructor
            · intro ⟨h1, _⟩; omega
            · intro ⟨h1, _⟩; omega
          exfalso
          have ⟨i, hi, hedge_eq⟩ := buildPathAux_edges_consecutive cycle hne hadj_path
              s(cycle.getLast hne, cycle.head hne) hclose_in
          exact closing_edge_not_consecutive cycle hnodup hne hk_ge i hi hedge_eq
        · -- buildPathAux.edges.Nodup
          rw [← SimpleGraph.Walk.isTrail_def]
          exact buildPathAux_isTrail cycle hnodup hne hadj_path
      · -- ne_nil
        intro heq
        have hlen_zero : (buildCycle cycle hne hadj_path hadj_close).length = 0 := by
          rw [heq]; simp
        have hlen_pos := buildCycle_length cycle hne hlen_ge hadj_path hadj_close
        omega
    · -- support.tail.Nodup
      rw [buildCycle_support, List.tail_append_of_ne_nil hne]
      rw [List.nodup_append]
      constructor
      · -- cycle.tail.Nodup
        match cycle with
        | [] => exact absurd rfl hne
        | x :: xs => exact (List.nodup_cons.mp hnodup).2
      constructor
      · -- [cycle.head].Nodup
        exact List.nodup_singleton _
      · -- Disjointness: ∀ a ∈ cycle.tail, ∀ b ∈ [cycle.head], a ≠ b
        intro a ha b hb
        simp only [List.mem_singleton] at hb
        subst hb
        match cycle with
        | [] => exact absurd rfl hne
        | x :: xs =>
          intro heq
          have hhead_not_in_tail : x ∉ xs := (List.nodup_cons.mp hnodup).1
          simp only [List.head_cons, List.tail_cons] at ha heq
          subst heq
          exact hhead_not_in_tail ha
  · -- Length equals k
    rw [buildCycle_length cycle hne hlen_ge hadj_path hadj_close, hlen]

/-! ## Main Theorems -/

/-- Completeness: If graph has no k-cycle, CNF is satisfied -/
theorem encodeCkFree_complete {n k : Nat} (σ : Assignment n)
    (hfree : Constraint.NoCycleOfLength (PropGraph.fromAssignment σ).toSimpleGraph k) :
    CNF.eval σ (encodeCkFree n k) = true := by
  unfold CNF.eval encodeCkFree
  split_ifs with hk
  · -- k < 3: empty CNF
    simp
  · -- k ≥ 3
    push_neg at hk
    rw [List.all_eq_true]
    intro clause hmem
    simp only [List.mem_map] at hmem
    obtain ⟨cycle, hcycle_mem, hclause_eq⟩ := hmem
    rw [← hclause_eq]
    by_contra hnotsat
    simp only [Bool.not_eq_true] at hnotsat
    have hlen := canonicalCycles_length hcycle_mem
    have hlen_ge : 2 ≤ cycle.length := by omega
    have hedges : ∀ e ∈ cycleEdges cycle,
        (PropGraph.fromAssignment σ).toSimpleGraph.Adj e.1 e.2 := by
      intro e he_mem
      have hnodup := canonicalCycles_nodup hcycle_mem
      have hne := cycleEdges_distinct cycle hnodup hlen_ge e he_mem
      have hlit_exists : ∃ (hij : (normalizeEdge e).1 < (normalizeEdge e).2),
          Literal.neg (PropVar.edge (normalizeEdge e).1 (normalizeEdge e).2 hij) ∈
          forbidCycleClause cycle := by
        unfold normalizeEdge forbidCycleClause
        split_ifs with h
        · refine ⟨h, ?_⟩
          simp only [List.mem_filterMap]
          refine ⟨e, he_mem, ?_⟩
          simp only [normalizeEdge, h, if_true]
          split_ifs with h'; rfl; exact absurd h h'
        · push_neg at h
          have hij : e.2.val < e.1.val := Nat.lt_of_le_of_ne h (fun heq => hne (Fin.ext heq.symm))
          refine ⟨hij, ?_⟩
          simp only [List.mem_filterMap]
          refine ⟨e, he_mem, ?_⟩
          have hnotlt : ¬(e.1.val < e.2.val) := fun h' => Nat.lt_irrefl _ (Nat.lt_trans h' hij)
          simp only [normalizeEdge, hnotlt, if_false]
          split_ifs with h'; rfl; exact absurd hij h'
      obtain ⟨hij, hlit_mem⟩ := hlit_exists
      unfold forbidCycleClause Clause.eval at hnotsat
      rw [List.any_eq_false] at hnotsat
      have hlit_false := hnotsat _ hlit_mem
      simp only [Literal.eval, Literal.neg] at hlit_false
      have hedge_true : σ (PropVar.edge (normalizeEdge e).1 (normalizeEdge e).2 hij) = true := by
        cases hv : σ (PropVar.edge (normalizeEdge e).1 (normalizeEdge e).2 hij)
        · simp [hv] at hlit_false
        · rfl
      have hadj_norm : (PropGraph.fromAssignment σ).toSimpleGraph.Adj
          (normalizeEdge e).1 (normalizeEdge e).2 := by
        show (PropGraph.fromAssignment σ).edge (normalizeEdge e).1 (normalizeEdge e).2 = true
        simp only [PropGraph.fromAssignment, hij]
        exact hedge_true
      unfold normalizeEdge at hadj_norm
      split_ifs at hadj_norm with h
      · exact hadj_norm
      · exact hadj_norm.symm
    have ⟨v, w, hw_cycle, hw_len⟩ := canonicalCycles_forms_walk hcycle_mem (by omega) hedges
    exact hfree v w hw_cycle hw_len

/-! ### Helper Lemmas for Soundness -/

/-- Extract cycle vertices from a Walk: support without the repeated endpoint -/
def cycleVerticesOfWalk {n : Nat} {G : SimpleGraph (Fin n)} {v : Fin n}
    (w : G.Walk v v) : List (Fin n) :=
  w.support.dropLast

/-- For a cycle Walk, cycleVerticesOfWalk has length equal to Walk length -/
lemma cycleVerticesOfWalk_length {n : Nat} {G : SimpleGraph (Fin n)} {v : Fin n}
    (w : G.Walk v v):
    (cycleVerticesOfWalk w).length = w.length := by
  unfold cycleVerticesOfWalk
  rw [List.length_dropLast, SimpleGraph.Walk.length_support]
  omega

/-- For a cycle, cycleVerticesOfWalk is nodup -/
lemma cycleVerticesOfWalk_nodup {n : Nat} {G : SimpleGraph (Fin n)} {v : Fin n}
    (w : G.Walk v v) (hw : w.IsCycle) :
    (cycleVerticesOfWalk w).Nodup := by
  unfold cycleVerticesOfWalk
  have htail_nodup := hw.2
  have hne := hw.1.2
  have hrotate : w.support.dropLast.rotate 1 = w.support.tail := by
    cases w with
    | nil => exact absurd rfl hne
    | cons hadj w' =>
      simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
      have hne' : w'.support ≠ [] := SimpleGraph.Walk.support_ne_nil w'
      have hw'_ends_at_v : w'.support.getLast hne' = v := SimpleGraph.Walk.getLast_support w'
      simp only [List.dropLast_cons_of_ne_nil hne']
      rw [List.rotate_cons_succ, List.rotate_zero]
      simp only [← hw'_ends_at_v, List.dropLast_append_getLast]
  rw [← List.nodup_rotate (n := 1), hrotate]
  exact htail_nodup

/-- Find the index of the minimum element -/
def minIndex {α : Type*} [DecidableEq α] [LinearOrder α] (l : List α) : Nat :=
  match l with
  | [] => 0
  | x :: _ =>
    let minVal := l.foldl min x
    l.findIdx (· = minVal)

/-! ### Helper lemmas for minIndex -/

/-- foldl min is at most the initial value -/
lemma foldl_min_le_init {α : Type*} [LinearOrder α] (x : α) (l : List α) :
    l.foldl min x ≤ x := by
  induction l generalizing x with
  | nil => exact le_refl _
  | cons y ys ih =>
    simp only [List.foldl_cons]
    calc ys.foldl min (min x y) ≤ min x y := ih (min x y)
      _ ≤ x := min_le_left x y

/-- foldl min x is in the list or equals x -/
lemma foldl_min_mem_or_eq {α : Type*} [LinearOrder α] (x : α) (l : List α) :
    l.foldl min x = x ∨ l.foldl min x ∈ l := by
  induction l generalizing x with
  | nil => left; rfl
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases ih (min x y) with heq | hmem
    · rw [heq]
      rcases min_choice x y with hxy | hxy
      · left; exact hxy
      · right; rw [hxy]; exact List.mem_cons_self
    · right; exact List.mem_cons_of_mem y hmem

/-- foldl min is at most each element -/
lemma foldl_min_le_mem {α : Type*} [LinearOrder α] (x : α) (l : List α) :
    ∀ y ∈ l, l.foldl min x ≤ y := by
  induction l generalizing x with
  | nil => simp
  | cons z zs ih =>
    intro y hy
    simp only [List.foldl_cons, List.mem_cons] at hy ⊢
    rcases hy with rfl | hy
    · calc zs.foldl min (min x y) ≤ min x y := foldl_min_le_init (min x y) zs
        _ ≤ y := min_le_right x y
    · exact ih (min x z) y hy

/-- The minimum is in the list (for cons list) -/
lemma foldl_min_mem_cons {α : Type*} [LinearOrder α] (x : α) (xs : List α) :
    (x :: xs).foldl min x ∈ x :: xs := by
  simp only [List.foldl_cons, min_self]
  rcases foldl_min_mem_or_eq x xs with heq | hmem
  · rw [heq]; exact List.mem_cons_self
  · exact List.mem_cons_of_mem x hmem

/-- minIndex gives a valid index for nonempty list -/
lemma minIndex_lt_length {α : Type*} [DecidableEq α] [LinearOrder α]
    (l : List α) (hne : l ≠ []) : minIndex l < l.length := by
  unfold minIndex
  match l with
  | [] => exact absurd rfl hne
  | x :: xs =>
    apply List.findIdx_lt_length_of_exists
    use (x :: xs).foldl min x
    exact ⟨foldl_min_mem_cons x xs, by simp⟩

/-- The element at minIndex equals the foldl min result -/
lemma getElem_minIndex_eq_foldl_min {α : Type*} [DecidableEq α] [LinearOrder α]
    (l : List α) (hne : l ≠ []) (h : minIndex l < l.length) :
    l[minIndex l] = l.foldl min (l.head hne) := by
  unfold minIndex at h ⊢
  match l with
  | [] => exact absurd rfl hne
  | x :: xs =>
    simp only [List.head_cons]
    have hfind := List.findIdx_getElem (w := h)
    simp only [decide_eq_true_eq] at hfind
    exact hfind

/-- After rotation by minIndex, the first element is the minimum -/
lemma rotate_minIndex_head_le {n : Nat} (l : List (Fin n)) (hne : l ≠ [])
    (hne' : l.rotate (minIndex l) ≠ []) :
    ∀ y ∈ l.rotate (minIndex l),
      (l.rotate (minIndex l)).head hne' ≤ y := by
  intro y hy
  rw [List.mem_rotate] at hy
  have hlen : minIndex l < l.length := minIndex_lt_length l hne
  have hrot_head : (l.rotate (minIndex l)).head hne' = l[minIndex l] := by
    rw [List.head_eq_getElem hne', List.getElem_rotate]
    congr 1
    simp only [zero_add]
    exact Nat.mod_eq_of_lt hlen
  rw [hrot_head, getElem_minIndex_eq_foldl_min l hne hlen]
  exact foldl_min_le_mem (l.head hne) l y hy

/-- For nodup list with ≥2 elements, second ≠ last in y::rest -/
lemma nodup_second_ne_last {α : Type*} [DecidableEq α] (y : α) (rest : List α)
    (hnodup : (y :: rest).Nodup) (hne : rest ≠ []) :
    y ≠ rest.getLast hne := by
  intro heq
  have hmem : rest.getLast hne ∈ rest := List.getLast_mem hne
  rw [← heq] at hmem
  exact (List.nodup_cons.mp hnodup).1 hmem

/-- Canonicalize a cycle: rotate to put minimum first, then possibly reverse direction.
    For a cycle, reversing direction means keeping the first vertex (minimum) fixed
    and reversing the order of the remaining vertices. -/
def canonicalizeCycle {n : Nat} (l : List (Fin n)) : List (Fin n) :=
  let rotated := l.rotate (minIndex l)
  match rotated with
  | [] => []
  | [x] => [x]
  | x :: y :: rest =>
    let last := rest.getLast?.getD y
    if y < last then rotated else x :: (y :: rest).reverse

/-- canonicalizeCycle preserves length -/
lemma canonicalizeCycle_length {n : Nat} (l : List (Fin n)) :
    (canonicalizeCycle l).length = l.length := by
  unfold canonicalizeCycle
  have hrot : (l.rotate (minIndex l)).length = l.length := List.length_rotate _ _
  generalize hg : l.rotate (minIndex l) = rotated
  match rotated with
  | [] => simp [← hrot, hg]
  | [_] => simp [← hrot, hg]
  | a :: b :: rest =>
    simp only
    split_ifs
    · simp [← hrot, hg]
    · simp [List.length_reverse, ← hrot, hg]

/-- canonicalizeCycle preserves nodup -/
lemma canonicalizeCycle_nodup {n : Nat} (l : List (Fin n)) (hnodup : l.Nodup) :
    (canonicalizeCycle l).Nodup := by
  unfold canonicalizeCycle
  have hrot_nodup : (l.rotate (minIndex l)).Nodup := List.nodup_rotate.mpr hnodup
  generalize hg : l.rotate (minIndex l) = rotated
  rw [hg] at hrot_nodup
  match rotated with
  | [] => simp
  | [_] => simp
  | x :: y :: rest =>
    simp only
    split_ifs
    · exact hrot_nodup
    · -- else branch: x :: (y :: rest).reverse
      rw [List.nodup_cons] at hrot_nodup ⊢
      constructor
      · -- x ∉ (y :: rest).reverse
        rw [List.mem_reverse]
        exact hrot_nodup.1
      · -- (y :: rest).reverse.Nodup
        exact List.nodup_reverse.mpr hrot_nodup.2

/-- A nodup list from Fin n has length at most n -/
lemma nodup_length_le {n : Nat} {l : List (Fin n)} (h : l.Nodup) : l.length ≤ n := by
  have : l.length ≤ Fintype.card (Fin n) := List.Nodup.length_le_card h
  simp only [Fintype.card_fin] at this
  exact this

/-- The canonical form of a nodup k-list is in canonicalCycles -/
lemma canonicalizeCycle_mem_canonicalCycles {n k : Nat} (l : List (Fin n))
    (hnodup : l.Nodup) (hlen : l.length = k) (hk : 3 ≤ k) :
    canonicalizeCycle l ∈ canonicalCycles n k := by
  unfold canonicalCycles
  simp only [List.mem_filter]
  constructor
  · -- In orderedKPermutations
    apply mem_orderedKPermutations_of_nodup_length
    · exact (canonicalizeCycle_length l).trans hlen
    · exact canonicalizeCycle_nodup l hnodup
    · rw [← hlen]; exact nodup_length_le hnodup
  · -- Satisfies isCanonicalCycle
    unfold canonicalizeCycle isCanonicalCycle
    have hne : l ≠ [] := by intro heq; rw [heq] at hlen; simp at hlen; omega
    have hrot_ne : l.rotate (minIndex l) ≠ [] := by
      simp only [ne_eq, List.rotate_eq_nil_iff]; exact hne
    have hrot_len : (l.rotate (minIndex l)).length = k := by
      rw [List.length_rotate]; exact hlen
    have hrot_nodup : (l.rotate (minIndex l)).Nodup := List.nodup_rotate.mpr hnodup
    generalize hg : l.rotate (minIndex l) = rotated
    rw [hg] at hrot_ne hrot_len hrot_nodup
    match rotated with
    | [] => simp at hrot_ne
    | [_] => simp at hrot_len; omega
    | x :: y :: rest =>
      simp only [List.head?, List.getLast?]

      have hx_min : (y :: rest).all (x ≤ ·) = true := by
        rw [List.all_eq_true]
        intro z hz
        simp only [decide_eq_true_eq]
        have hz' : z ∈ x :: y :: rest := List.mem_cons_of_mem x hz
        have hrot_ne' : l.rotate (minIndex l) ≠ [] := by simp [List.rotate_eq_nil_iff, hne]
        have hhead_le := rotate_minIndex_head_le l hne hrot_ne'
        have hhead_eq : (l.rotate (minIndex l)).head hrot_ne' = x := by
          simp only [hg, List.head_cons]
        have hz_rot : z ∈ l.rotate (minIndex l) := by rw [hg]; exact hz'
        have := hhead_le z hz_rot
        rw [hhead_eq] at this
        exact this

      have hlast_eq_getLast : rest.getLast?.getD y = (x :: y :: rest).getLast (List.cons_ne_nil _ _) := by
        cases rest with
        | nil => simp [List.getLast]
        | cons z zs =>
          simp only [List.getLast_cons_cons]
          rfl

      split_ifs with hdir
      · -- y < last case: keep rotated, so second = y, last' = rest.getLast?.getD y
        cases rest with
        | nil =>
          simp only [Option.getD_none] at hdir
          exact absurd hdir (Nat.lt_irrefl _)
        | cons z zs =>
          rw [Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · -- (y :: z :: zs).all (x ≤ ·) = true (exactly hx_min)
            exact hx_min
          · -- y < (z :: zs).getLast
            simp only [Option.getD_some] at hdir
            exact hdir
      · -- y ≥ last case: reverse, result is x :: (y :: rest).reverse
        cases rest with
        | nil =>
          simp at hrot_len
          omega
        | cons z zs =>
          have hrev_struct : (y :: z :: zs).reverse = (z :: zs).reverse ++ [y] :=
            List.reverse_cons
          have hzs_rev_ne : (z :: zs).reverse ≠ [] := by simp
          obtain ⟨a, as, hzs_rev⟩ := List.exists_cons_of_ne_nil hzs_rev_ne
          simp only [hrev_struct, hzs_rev, List.cons_append]
          have hne_tail : as ++ [y] ≠ [] := by simp
          simp only [List.getLast_cons hne_tail, List.getLast_append_singleton,
                     Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · -- All elements satisfy x ≤ element
            rw [List.all_eq_true]
            intro w hw
            rw [List.all_eq_true] at hx_min
            have hmem : w ∈ (y :: z :: zs) := by
              have : w ∈ (y :: z :: zs).reverse := by
                simp only [hrev_struct, hzs_rev, List.cons_append]
                exact hw
              exact List.mem_reverse.mp this
            exact hx_min w hmem
          · -- a < y where a = (z :: zs).getLast
            have hzs_ne : z :: zs ≠ [] := List.cons_ne_nil z zs
            have ha_eq : a = (z :: zs).getLast hzs_ne := by
              have h1 : (z :: zs).reverse.head? = some a := by simp [hzs_rev]
              rw [List.head?_reverse] at h1
              have h2 : (z :: zs).getLast? = some ((z :: zs).getLast hzs_ne) :=
                List.getLast?_eq_getLast hzs_ne
              rw [h2] at h1
              exact Option.some_injective _ h1.symm
            have hle : (z :: zs).getLast hzs_ne ≤ y := by
              have h_getLast : (z :: zs).getLast? = some ((z :: zs).getLast hzs_ne) :=
                List.getLast?_eq_getLast hzs_ne
              simp only [Option.getD_some] at hdir
              exact Fin.not_lt.mp hdir
            have hne : y ≠ (z :: zs).getLast hzs_ne := by
              rw [List.nodup_cons] at hrot_nodup
              obtain ⟨_, hnodup'⟩ := hrot_nodup
              rw [List.nodup_cons] at hnodup'
              obtain ⟨hy_notin, _⟩ := hnodup'
              intro heq
              have hmem : (z :: zs).getLast hzs_ne ∈ (z :: zs) := List.getLast_mem _
              rw [← heq] at hmem
              exact hy_notin hmem
            rw [ha_eq]
            rw [Fin.lt_iff_val_lt_val]
            rw [Fin.le_iff_val_le_val] at hle
            have hne' : ((z :: zs).getLast hzs_ne).val ≠ y.val :=
              fun h => hne (Fin.ext h).symm
            exact Nat.lt_of_le_of_ne hle hne'

/-- Helper: zip with appended singleton preserves structure -/
lemma zip_append_singleton {α : Type*} (l1 l2 : List α) (a : α)
    (hne : l1 ≠ []) (hlen : l1.length = l2.length + 1) :
    (l1 ++ [a]).zip (l2 ++ [a]) = l1.zip l2 ++ [(l1.getLast hne, a)] := by
  match l1, l2 with
  | [], _ => exact absurd rfl hne
  | [x], [] => simp [List.getLast_singleton]
  | [x], _ :: _ => simp at hlen
  | x :: y :: xs, [] => simp at hlen
  | x :: y :: xs, z :: zs =>
    simp only [List.length_cons] at hlen
    have hlen' : (y :: xs).length = zs.length + 1 := by
      simp only [List.length_cons] at hlen ⊢; omega
    have hne' : y :: xs ≠ [] := List.cons_ne_nil y xs
    simp only [List.cons_append, List.zip_cons_cons, List.cons_inj_right]
    have ih := zip_append_singleton (y :: xs) zs a hne' hlen'
    simp only [List.cons_append] at ih
    rw [ih]
    simp only [List.getLast_cons hne']
termination_by l1.length

/-- Helper: getLast equals getLast?.getD for nonempty lists -/
lemma getLast_eq_getLast?_getD {α : Type*} (l : List α) (hne : l ≠ []) (d : α) :
    l.getLast hne = l.getLast?.getD d := by
  simp [List.getLast?_eq_getLast hne]

/-- Helper: getLast? of cons append singleton -/
lemma getLast?_cons_append_singleton {α : Type*} (z : α) (rest : List α) (x : α) :
    (z :: (rest ++ [x])).getLast? = some x := by
  cases rest with
  | nil => simp
  | cons w ws =>
    simp only [List.cons_append, List.getLast?_cons_cons]
    exact getLast?_cons_append_singleton w ws x

lemma getLast?_getD_cons_append_singleton {α : Type*} (z : α) (rest : List α) (x d : α) :
    (z :: (rest ++ [x])).getLast?.getD d = x := by
  rw [getLast?_cons_append_singleton]
  simp

/-- Helper: rotate 1 preserves edge set -/
lemma cycleEdges_rotate_one {n : Nat} (l : List (Fin n)) :
    (cycleEdges (l.rotate 1)).toFinset = (cycleEdges l).toFinset := by
  match l with
  | [] => simp [cycleEdges]
  | [_] => simp [cycleEdges, List.rotate]
  | [x, y] =>
    simp [cycleEdges, List.zip_cons_cons, List.getLast?, List.rotate, Finset.ext_iff]
    intro a b; tauto
  | x :: y :: z :: rest =>
    simp only [List.rotate_cons_succ, List.rotate_zero]
    simp only [List.cons_append]
    unfold cycleEdges
    simp only [List.zip_cons_cons]
    have hlast_lhs : (z :: (rest ++ [x])).getLast?.getD y = x :=
      getLast?_getD_cons_append_singleton z rest x y
    have hlast_rhs : (y :: z :: rest).getLast?.getD x = (z :: rest).getLast?.getD x := by
      simp [List.getLast?_cons_cons]
    rw [hlast_lhs, hlast_rhs]
    have hne_zr : z :: rest ≠ [] := List.cons_ne_nil z rest
    have hlen_zr : (z :: rest).length = rest.length + 1 := by simp
    have hzip : (z :: (rest ++ [x])).zip (rest ++ [x]) =
                (z :: rest).zip rest ++ [((z :: rest).getLast hne_zr, x)] := by
      have h := zip_append_singleton (z :: rest) rest x hne_zr hlen_zr
      simp only [List.cons_append] at h
      exact h
    rw [hzip]
    have hlast_eq : (z :: rest).getLast hne_zr = (z :: rest).getLast?.getD x :=
      getLast_eq_getLast?_getD (z :: rest) hne_zr x
    rw [hlast_eq]
    apply Finset.ext
    intro ⟨a, b⟩
    simp only [List.toFinset_append, List.toFinset_cons, Finset.mem_union, Finset.mem_insert,
               List.mem_toFinset, List.mem_nil_iff, or_false, Prod.mk.injEq]
    tauto

/-- Edges of a rotation are the same as edges of the original (as a set) -/
lemma cycleEdges_rotate {n : Nat} (l : List (Fin n)) (r : Nat) :
    (cycleEdges (l.rotate r)).toFinset = (cycleEdges l).toFinset := by
  induction r with
  | zero => simp [List.rotate_zero]
  | succ r ih =>
    rw [← List.rotate_rotate]
    rw [cycleEdges_rotate_one, ih]

/-- Helper: consecutive pairs in reversed list correspond to swapped pairs in original -/
lemma zip_reverse_mem_swap {α : Type*} (l : List α) (a b : α)
    (h : (a, b) ∈ l.reverse.zip l.reverse.tail) : (b, a) ∈ l.zip l.tail := by
  have hlen_ge_2 : l.length ≥ 2 := by
    by_contra hlt
    push_neg at hlt
    match l with
    | [] => simp at h
    | [x] => simp at h
  rw [List.mem_iff_getElem] at h ⊢
  obtain ⟨i, hi, heq⟩ := h
  have hi_orig := hi
  rw [List.length_zip, List.length_reverse, List.length_tail, List.length_reverse] at hi
  have hi' : i < l.length - 1 := by omega
  have hi_rev : i < l.reverse.length := by rw [List.length_reverse]; omega
  have hi_rev_succ : i + 1 < l.reverse.length := by rw [List.length_reverse]; omega
  have hi_tail : i < l.reverse.tail.length := by rw [List.length_tail, List.length_reverse]; omega
  have ha : a = l.reverse[i] := by
    have hzip := List.getElem_zip (h := hi_orig)
    rw [hzip] at heq
    exact (Prod.mk.inj heq).1.symm
  have hb : b = l.reverse[i + 1] := by
    have hzip := List.getElem_zip (h := hi_orig)
    have htail : l.reverse.tail[i]'hi_tail = l.reverse[i + 1] := by
      rw [List.getElem_tail]
    rw [htail] at hzip
    rw [hzip] at heq
    exact (Prod.mk.inj heq).2.symm
  rw [List.getElem_reverse hi_rev] at ha
  rw [List.getElem_reverse hi_rev_succ] at hb
  let j := l.length - 2 - i
  have hj' : j < (l.zip l.tail).length := by
    rw [List.length_zip, List.length_tail]
    omega
  use j, hj'
  rw [List.getElem_zip]
  simp only [List.getElem_tail]
  ext
  · simp only [hb]
    congr 1
    omega
  · simp only [ha]
    congr 1
    omega

/-- Edges of reversed cycle correspond to swapped edges in original.
    For each edge e in cycleEdges l.reverse, either e or (e.2, e.1) is in cycleEdges l -/
lemma cycleEdges_reverse_mem_or_swap {n : Nat} (l : List (Fin n)) (e : Fin n × Fin n) :
    e ∈ cycleEdges l.reverse → e ∈ cycleEdges l ∨ (e.2, e.1) ∈ cycleEdges l := by
  match l with
  | [] => simp [cycleEdges]
  | [_] => simp [cycleEdges]
  | [x, y] =>
    unfold cycleEdges
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
               List.zip_cons_cons, List.zip_nil_right, List.getLast?, Option.getD_some,
               List.getLast_singleton, List.mem_cons, List.mem_nil_iff, or_false]
    intro h
    rcases h with heq | heq
    · left; right; exact heq  -- (y,x) is in original
    · left; left; exact heq   -- (x,y) is in original
  | [x, y, z] =>
    unfold cycleEdges
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
               List.zip_cons_cons, List.zip_nil_right, List.getLast?, Option.getD_some,
               List.mem_cons, List.mem_append, List.mem_nil_iff, or_false]
    intro h
    simp at h
    rcases h with h1 | h2 | h3
    · right; left; right; exact Prod.swap_inj.mp h1
    · right; left; left; exact Prod.swap_inj.mp h2
    · right; right; exact Prod.swap_inj.mp h3
  | a :: b :: c :: d :: rest =>
    intro he
    let l := a :: b :: c :: d :: rest
    have hl_ne : l ≠ [] := List.cons_ne_nil _ _
    have hrev_ne : l.reverse ≠ [] := by simp
    have hcycle_eq : cycleEdges l.reverse =
        l.reverse.zip l.reverse.tail ++
        [(l.reverse.getLast?.getD (l.reverse.head?.getD a), l.reverse.head?.getD a)] := by
      unfold cycleEdges
      have hlen : l.reverse.length ≥ 2 := by simp [l]
      match h : l.reverse with
      | [] => simp at h
      | [x] => have hlen' := congrArg List.length h; simp [l, List.length_reverse] at hlen'
      | x :: y :: zs => rfl
    rw [hcycle_eq] at he
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with hpath | hclose
    · -- e is in path edges of reversed list
      right
      have hswap := zip_reverse_mem_swap l e.1 e.2 hpath
      have hcycle_l : cycleEdges l =
          l.zip l.tail ++ [(l.getLast?.getD a, l.head?.getD a)] := by
        unfold cycleEdges
        rfl
      rw [hcycle_l]
      simp only [List.mem_append, List.mem_singleton]
      left
      exact hswap
    · -- e is the closing edge of reversed list
      right
      have hcycle_l : cycleEdges l =
          l.zip l.tail ++ [(l.getLast?.getD a, l.head?.getD a)] := by
        unfold cycleEdges
        rfl
      rw [hcycle_l]
      simp only [List.mem_append, List.mem_singleton]
      right
      have hhead : l.reverse.head hrev_ne = l.getLast hl_ne := List.head_reverse hrev_ne
      have hlast : l.reverse.getLast hrev_ne = l.head hl_ne := List.getLast_reverse hrev_ne
      simp only [List.getLast?_eq_getLast hrev_ne, List.head?_eq_head hrev_ne,
                 Option.getD_some] at hclose
      rw [hclose, hlast, hhead]
      simp only [List.getLast?_eq_getLast hl_ne, List.head?_eq_head hl_ne, Option.getD_some]

/-- Adjacency is preserved under cycle reversal -/
lemma cycleEdges_reverse_adj {n : Nat} {G : SimpleGraph (Fin n)} (l : List (Fin n))
    (hedges : ∀ e ∈ cycleEdges l, G.Adj e.1 e.2) :
    ∀ e ∈ cycleEdges l.reverse, G.Adj e.1 e.2 := by
  intro e he
  rcases cycleEdges_reverse_mem_or_swap l e he with hmem | hswap
  · exact hedges e hmem
  · exact (hedges (e.2, e.1) hswap).symm

/-- Helper: x :: tail.reverse = (x :: tail).reverse.rotate tail.length -/
lemma cons_reverse_eq_reverse_rotate {α : Type*} (x : α) (tail : List α) :
    x :: tail.reverse = (x :: tail).reverse.rotate tail.length := by
  induction tail with
  | nil => simp
  | cons y ys ih =>
    simp only [List.reverse_cons, List.length_cons]
    conv_rhs => rw [List.rotate_eq_drop_append_take_mod]
    have hlen : (ys.reverse ++ [y] ++ [x]).length = ys.length + 2 := by simp
    have hmod : (ys.length + 1) % (ys.length + 2) = ys.length + 1 := Nat.mod_eq_of_lt (by omega)
    simp only [hlen, hmod]
    have hassoc : ys.reverse ++ [y] ++ [x] = (ys.reverse ++ [y]) ++ [x] := by simp
    rw [hassoc]
    have hlen2 : (ys.reverse ++ [y]).length = ys.length + 1 := by simp
    have hdrop : List.drop (ys.length + 1) ((ys.reverse ++ [y]) ++ [x]) = [x] := by
      rw [List.drop_append, hlen2, Nat.sub_self, List.drop_zero]
      have hdrop_eq : List.drop (ys.length + 1) (ys.reverse ++ [y]) = [] := by
        rw [← hlen2]
        exact List.drop_length
      simp [hdrop_eq]
    have htake : List.take (ys.length + 1) ((ys.reverse ++ [y]) ++ [x]) = ys.reverse ++ [y] := by
      rw [List.take_append, hlen2]
      simp
    rw [hdrop, htake]
    simp

/-- Canonicalization preserves adjacency: if all edges of original are in G, so are all edges of canonical -/
lemma cycleEdges_canonicalize_adj {n : Nat} {G : SimpleGraph (Fin n)} (l : List (Fin n))
    (hedges : ∀ e ∈ cycleEdges l, G.Adj e.1 e.2) :
    ∀ e ∈ cycleEdges (canonicalizeCycle l), G.Adj e.1 e.2 := by
  unfold canonicalizeCycle
  generalize hrot : l.rotate (minIndex l) = rotated
  match rotated with
  | [] =>
    have hlen := List.length_rotate l (minIndex l)
    rw [hrot] at hlen
    simp only [List.length_nil] at hlen
    have hl : l = [] := List.eq_nil_of_length_eq_zero hlen.symm
    subst hl
    simp [cycleEdges]
  | [a] =>
    have hlen := List.length_rotate l (minIndex l)
    rw [hrot] at hlen
    simp only [List.length_singleton] at hlen
    match hl : l with
    | [] => simp at hlen
    | [b] =>
      simp only [List.rotate_singleton] at hrot
      have hab : b = a := List.singleton_injective hrot
      subst hab
      simp [cycleEdges]
    | _ :: _ :: _ => simp at hlen
  | x :: y :: rest =>
    simp only
    split_ifs with hdir
    · -- y < last: result is rotated, use cycleEdges_rotate
      rw [← hrot]
      intro e he
      have : e ∈ (cycleEdges (l.rotate (minIndex l))).toFinset := List.mem_toFinset.mpr he
      rw [cycleEdges_rotate] at this
      exact hedges e (List.mem_toFinset.mp this)
    · -- else: result is x :: (y :: rest).reverse
      have heq : x :: (y :: rest).reverse = (x :: y :: rest).reverse.rotate (y :: rest).length :=
        cons_reverse_eq_reverse_rotate x (y :: rest)
      rw [heq]
      intro e he
      have : e ∈ (cycleEdges ((x :: y :: rest).reverse.rotate (y :: rest).length)).toFinset :=
        List.mem_toFinset.mpr he
      rw [cycleEdges_rotate] at this
      have hedges_rev : ∀ e ∈ cycleEdges (x :: y :: rest).reverse, G.Adj e.1 e.2 := by
        have hedges_rot : ∀ e ∈ cycleEdges (l.rotate (minIndex l)), G.Adj e.1 e.2 := by
          intro e' he'
          have : e' ∈ (cycleEdges (l.rotate (minIndex l))).toFinset := List.mem_toFinset.mpr he'
          rw [cycleEdges_rotate] at this
          exact hedges e' (List.mem_toFinset.mp this)
        rw [hrot] at hedges_rot
        exact cycleEdges_reverse_adj (x :: y :: rest) hedges_rot
      exact hedges_rev e (List.mem_toFinset.mp this)

/-- Helper: Chain' and zip membership implies relation holds -/
lemma chain'_zip_adj {α : Type*} {R : α → α → Prop} {l : List α} {a b : α}
    (hchain : List.Chain' R l) (hmem : (a, b) ∈ l.zip l.tail) : R a b := by
  induction l with
  | nil => simp at hmem
  | cons x xs ih =>
    cases xs with
    | nil => simp at hmem
    | cons y ys =>
      simp only [List.zip_cons_cons, List.tail_cons, List.mem_cons] at hmem
      cases hmem with
      | inl heq =>
        simp only [Prod.mk.injEq] at heq
        rw [heq.1, heq.2]
        exact List.Chain'.rel_head hchain
      | inr hmem' =>
        have hchain' := List.Chain'.tail hchain
        exact ih hchain' hmem'

/-- Helper: Chain' is preserved under dropLast for nonempty lists -/
lemma chain'_dropLast {α : Type*} {R : α → α → Prop} {l : List α}
    (hne : l ≠ []) (hchain : List.Chain' R l) : List.Chain' R l.dropLast := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => simp [List.dropLast]
    | cons y ys =>
      simp only [List.dropLast_cons₂]
      have hchain_tail := List.Chain'.tail hchain
      have hne' : y :: ys ≠ [] := List.cons_ne_nil y ys
      have hdrop_chain := ih hne' hchain_tail
      cases ys with
      | nil =>
        simp only [List.dropLast_singleton, List.chain'_singleton]
      | cons z zs =>
        simp only [List.dropLast_cons₂] at hdrop_chain ⊢
        exact List.Chain'.cons_cons (List.Chain'.rel_head hchain) hdrop_chain

/-- The last element of dropLast in a walk's support is adjacent to the endpoint -/
lemma walk_dropLast_getLast_adj {n : Nat} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (w : G.Walk u v) (hlen : 2 ≤ w.length)
    (hne_drop : w.support.dropLast ≠ []) :
    G.Adj (w.support.dropLast.getLast hne_drop) v := by
  induction w with
  | nil => simp at hlen
  | cons hadj w' ih =>
    simp only [SimpleGraph.Walk.support_cons] at hne_drop ⊢
    cases w' with
    | nil => simp at hlen
    | cons hadj' w'' =>
      simp only [SimpleGraph.Walk.support_cons, List.dropLast_cons₂] at hne_drop ⊢
      cases w'' with
      | nil =>
        simp only [SimpleGraph.Walk.support_nil, List.dropLast_cons₂, List.dropLast_singleton,
                   List.getLast_cons_cons, List.getLast_singleton]
        exact hadj'
      | cons hadj'' w''' =>
        simp only [SimpleGraph.Walk.support_cons, List.dropLast_cons₂,
                   List.getLast_cons_cons] at hne_drop ⊢
        have hlen' : 2 ≤ (SimpleGraph.Walk.cons hadj' (SimpleGraph.Walk.cons hadj'' w''')).length := by
          simp only [SimpleGraph.Walk.length_cons]; omega
        exact ih hlen' (List.cons_ne_nil _ _)

/-- For a cycle Walk, all edges in cycleEdges are adjacent in the graph -/
lemma cycleEdges_adj_of_walk {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {v : Fin n}
    (w : G.Walk v v) (hw : w.IsCycle) :
    ∀ e ∈ cycleEdges (cycleVerticesOfWalk w), G.Adj e.1 e.2 := by
  intro e he
  unfold cycleVerticesOfWalk cycleEdges at he
  have hchain := w.chain'_adj_support
  have hne : w.support ≠ [] := SimpleGraph.Walk.support_ne_nil w
  have hchain_drop := chain'_dropLast hne hchain
  have hlen3 : 3 ≤ w.length := by
    have hne := hw.ne_nil
    have htrail := hw.isTrail
    cases w with
    | nil => exact absurd rfl hne
    | cons hadj w' =>
      cases w' with
      | nil => exact absurd hadj (G.loopless _)
      | cons hadj' w'' =>
        cases w'' with
        | nil =>
          exfalso
          have hedges := htrail.edges_nodup
          simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil] at hedges
          simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
                     List.nodup_nil, and_self, and_true] at hedges
          exact hedges Sym2.eq_swap
        | cons _ _ => simp only [SimpleGraph.Walk.length_cons]; omega
  match hsup : w.support.dropLast with
  | [] =>
    have : w.support.dropLast.length = w.length := by
      simp only [List.length_dropLast, SimpleGraph.Walk.length_support]
      omega
    simp only [hsup, List.length_nil] at this
    omega
  | [_] =>
    have : w.support.dropLast.length = w.length := by
      simp only [List.length_dropLast, SimpleGraph.Walk.length_support]
      omega
    simp only [hsup, List.length_singleton] at this
    omega
  | first :: second :: rest =>
    simp only [hsup, List.zip_cons_cons, List.mem_append, List.mem_cons] at he
    have hchain_matched : List.Chain' G.Adj (first :: second :: rest) := hsup ▸ hchain_drop
    cases he with
    | inl hpath =>
      cases hpath with
      | inl heq =>
        rw [heq]
        exact List.Chain'.rel_head hchain_matched
      | inr hmem =>
        have hchain_tail := List.Chain'.tail hchain_matched
        exact chain'_zip_adj hchain_tail hmem
    | inr hclose =>
      simp only [List.mem_nil_iff, or_false] at hclose
      rw [hclose]
      simp only
      have hrest_ne : second :: rest ≠ [] := List.cons_ne_nil _ _
      have hlast_eq : (second :: rest).getLast?.getD first = (second :: rest).getLast hrest_ne := by
        simp only [List.getLast?_eq_getLast hrest_ne, Option.getD_some]
      rw [hlast_eq]
      have hfirst_eq_v : first = v := by
        have h1 : w.support.head? = some v := by
          cases w with
          | nil => contradiction
          | cons _ _ => simp [SimpleGraph.Walk.support_cons]
        have h2 : w.support.dropLast.head? = some first := by rw [hsup]; rfl
        have h3 : w.support.dropLast.head? = w.support.head? := by
          cases w with
          | nil => contradiction
          | cons _ w' =>
            simp only [SimpleGraph.Walk.support_cons]
            cases w' with
            | nil => simp at hlen3
            | cons _ _ => simp [List.dropLast_cons₂]
        rw [h2, h1] at h3
        exact Option.some_injective _ h3
      rw [hfirst_eq_v]
      have hne_drop : w.support.dropLast ≠ [] := by rw [hsup]; exact List.cons_ne_nil _ _
      have hlast_eq' : (second :: rest).getLast hrest_ne = w.support.dropLast.getLast hne_drop := by
        simp only [hsup, List.getLast_cons_cons]
      rw [hlast_eq']
      exact walk_dropLast_getLast_adj w (by omega) hne_drop

/-- Soundness: If CNF is satisfied, graph has no k-cycle -/
theorem encodeCkFree_sound {n k : Nat} (σ : Assignment n)
    (hsat : CNF.eval σ (encodeCkFree n k) = true) :
    Constraint.NoCycleOfLength (PropGraph.fromAssignment σ).toSimpleGraph k := by
  intro v w hw_cycle hw_len
  by_contra _
  let vertices := cycleVerticesOfWalk w
  have hne : w ≠ SimpleGraph.Walk.nil := hw_cycle.1.2
  have hlen_v : vertices.length = k := cycleVerticesOfWalk_length w ▸ hw_len
  have hnodup_v : vertices.Nodup := cycleVerticesOfWalk_nodup w hw_cycle
  let canonical := canonicalizeCycle vertices
  by_cases hk : k < 3
  · -- k < 3: cycles of length < 3 don't exist (no loops, no multi-edges)
    have h3 : 3 ≤ w.length := by
      have hne := hw_cycle.ne_nil
      have htrail := hw_cycle.isTrail
      cases w with
      | nil => exact absurd rfl hne
      | cons hadj w' =>
        simp only [SimpleGraph.Walk.length_cons]
        cases w' with
        | nil => exfalso; exact (PropGraph.fromAssignment σ).toSimpleGraph.loopless _ hadj
        | cons hadj' w'' =>
          simp only [SimpleGraph.Walk.length_cons]
          cases w'' with
          | nil =>
            exfalso
            have hedges := htrail.edges_nodup
            simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil] at hedges
            simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
                       List.nodup_nil, and_self, and_true] at hedges
            exact hedges Sym2.eq_swap
          | cons _ _ => simp only [SimpleGraph.Walk.length_cons]; omega
    omega
  · push_neg at hk
    have hmem : canonical ∈ canonicalCycles n k :=
      canonicalizeCycle_mem_canonicalCycles vertices hnodup_v hlen_v hk
    have hedges_v : ∀ e ∈ cycleEdges vertices, (PropGraph.fromAssignment σ).toSimpleGraph.Adj e.1 e.2 :=
      cycleEdges_adj_of_walk w hw_cycle
    have hedges_c : ∀ e ∈ cycleEdges canonical, (PropGraph.fromAssignment σ).toSimpleGraph.Adj e.1 e.2 :=
      cycleEdges_canonicalize_adj vertices hedges_v
    have hclause_mem : forbidCycleClause canonical ∈ encodeCkFree n k := by
      unfold encodeCkFree
      split_ifs with hk'
      · omega
      · simp only [List.mem_map]
        exact ⟨canonical, hmem, rfl⟩
    unfold CNF.eval at hsat
    rw [List.all_eq_true] at hsat
    have hclause_sat := hsat (forbidCycleClause canonical) hclause_mem
    have hclause_false : Clause.eval σ (forbidCycleClause canonical) = false := by
      unfold forbidCycleClause Clause.eval
      rw [List.any_eq_false]
      intro lit hlit_mem
      simp only [List.mem_filterMap] at hlit_mem
      obtain ⟨e, he_mem, hlit_eq⟩ := hlit_mem
      unfold normalizeEdge at hlit_eq
      have hadj := hedges_c e he_mem
      split_ifs at hlit_eq with hij
      · -- e.1.val < e.2.val case, so literal is neg (.edge e.1 e.2 _)
        simp only [Option.some.injEq] at hlit_eq
        rw [← hlit_eq]
        have hij' : e.1 < e.2 := hij
        rw [PropGraph_adj_iff_edge] at hadj
        simp only [dif_pos hij'] at hadj
        simp only [Literal.eval, Literal.neg, hadj]
        decide
      · -- e.1.val ≥ e.2.val case (normalized to (e.2, e.1))
        simp only [Option.some.injEq] at hlit_eq
        rw [← hlit_eq]
        have hadj' := hadj.symm
        rename_i hji
        have hji' : e.2 < e.1 := hji
        rw [PropGraph_adj_iff_edge] at hadj'
        simp only [dif_pos hji'] at hadj'
        simp only [Literal.eval, Literal.neg, hadj']
        decide
    rw [hclause_false] at hclause_sat
    exact Bool.false_ne_true hclause_sat

/-- Correctness: CNF satisfied ↔ no k-cycle -/
theorem encodeCkFree_correct {n k : Nat} (σ : Assignment n) :
    CNF.eval σ (encodeCkFree n k) = true ↔
    Constraint.NoCycleOfLength (PropGraph.fromAssignment σ).toSimpleGraph k :=
  ⟨encodeCkFree_sound σ, encodeCkFree_complete σ⟩

/-! ## encodeMinGirth Proofs -/

/-- Helper: cycles have length at least 3 -/
lemma cycle_length_ge_three {V : Type*} {G : SimpleGraph V}
    {v : V} {w : G.Walk v v} (hw : w.IsCycle) : 3 ≤ w.length := by
  have hne := hw.ne_nil
  have htrail := hw.isTrail
  cases w with
  | nil => exact absurd rfl hne
  | cons hadj w' =>
    simp only [SimpleGraph.Walk.length_cons]
    cases w' with
    | nil =>
      exfalso; exact G.loopless _ hadj
    | cons hadj' w'' =>
      simp only [SimpleGraph.Walk.length_cons]
      cases w'' with
      | nil =>
        exfalso
        have hedges := htrail.edges_nodup
        simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil] at hedges
        simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
                   List.nodup_nil, and_self, and_true] at hedges
        exact hedges Sym2.eq_swap
      | cons hadj'' w''' =>
        simp only [SimpleGraph.Walk.length_cons]; omega

/-- Soundness: If CNF is satisfied, girth is at least g -/
theorem encodeMinGirth_sound {n g : Nat} (σ : Assignment n)
    (hsat : CNF.eval σ (encodeMinGirth n g) = true) :
    Constraint.GirthAtLeast (PropGraph.fromAssignment σ).toSimpleGraph g := by
  intro v w hw_cycle
  by_contra hlt
  push_neg at hlt
  have hw_len_ge := cycle_length_ge_three hw_cycle
  unfold encodeMinGirth at hsat
  split_ifs at hsat with hg
  · -- g ≤ 3: CNF is empty, but then g ≤ 3 and any cycle has length ≥ 3 ≥ g
    omega
  · -- g > 3: CNF is concatenation of encodeCkFree for lengths 3..g-1
    push_neg at hg
    have heq : ∀ (init : CNF (PropVar n)), (List.range (g - 3)).foldl (fun acc l => acc ++ encodeCkFree n (l + 3)) init =
               ((List.range (g - 3)).map (fun l => encodeCkFree n (l + 3))).foldl (· ++ ·) init := by
      intro init
      induction (List.range (g - 3)) generalizing init with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.foldl_cons, List.map_cons]
        exact ih (init ++ encodeCkFree n (x + 3))
    rw [heq] at hsat
    have hw_in_range : w.length - 3 ∈ List.range (g - 3) := by
      simp only [List.mem_range]
      omega
    have hck_mem : encodeCkFree n w.length ∈
        (List.range (g - 3)).map (fun l => encodeCkFree n (l + 3)) := by
      simp only [List.mem_map]
      refine ⟨w.length - 3, hw_in_range, ?_⟩
      congr 1
      omega
    have hck_sat := CNF_eval_foldl_append_member σ _ [] hsat _ hck_mem
    have hno_cycle := encodeCkFree_sound σ hck_sat
    exact hno_cycle v w hw_cycle rfl

/-- Completeness: If girth is at least g, CNF is satisfied -/
theorem encodeMinGirth_complete {n g : Nat} (σ : Assignment n)
    (hfree : Constraint.GirthAtLeast (PropGraph.fromAssignment σ).toSimpleGraph g) :
    CNF.eval σ (encodeMinGirth n g) = true := by
  unfold encodeMinGirth
  split_ifs with hg
  · -- g ≤ 3: CNF is empty
    simp [CNF.eval]
  · -- g > 3: Need to show foldl result is satisfied
    push_neg at hg
    have h_no_short : ∀ k, 3 ≤ k → k < g →
        Constraint.NoCycleOfLength (PropGraph.fromAssignment σ).toSimpleGraph k := by
      intro k hk_ge hk_lt v w hw_cycle hw_len
      have := hfree v w hw_cycle
      omega
    have hlist : ∀ f ∈ (List.range (g - 3)).map (fun l => encodeCkFree n (l + 3)),
        CNF.eval σ f = true := by
      intro f hf
      simp only [List.mem_map] at hf
      obtain ⟨l, hl_range, rfl⟩ := hf
      simp only [List.mem_range] at hl_range
      apply encodeCkFree_complete
      apply h_no_short
      · omega
      · omega
    have heq : ∀ (init : CNF (PropVar n)), (List.range (g - 3)).foldl (fun acc l => acc ++ encodeCkFree n (l + 3)) init =
               ((List.range (g - 3)).map (fun l => encodeCkFree n (l + 3))).foldl (· ++ ·) init := by
      intro init
      induction (List.range (g - 3)) generalizing init with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.foldl_cons, List.map_cons]
        exact ih (init ++ encodeCkFree n (x + 3))
    rw [heq]
    exact CNF_eval_foldl_append_true σ _ [] (by simp [CNF.eval]) hlist

/-! ## encodeMinGirthCompact Proofs -/

/-! ### Key Lemmas for Compact Encoding -/

/-- Get the minimum vertex in a cycle's support -/
def cycleMinVertex {n : Nat} {G : SimpleGraph (Fin n)} {v : Fin n}
    (w : G.Walk v v) : Fin n :=
  (cycleVerticesOfWalk w).foldl min (w.support.head (SimpleGraph.Walk.support_ne_nil w))

/-- The minimum vertex is in the cycle's support -/
lemma cycleMinVertex_mem_support {n : Nat} {G : SimpleGraph (Fin n)} {v : Fin n}
    (w : G.Walk v v) :
    cycleMinVertex w ∈ w.support := by
  unfold cycleMinVertex cycleVerticesOfWalk
  have hsup_ne := SimpleGraph.Walk.support_ne_nil w
  rcases foldl_min_mem_or_eq (w.support.head hsup_ne) w.support.dropLast with heq | hmem
  · rw [heq]; exact List.head_mem hsup_ne
  · exact List.mem_of_mem_dropLast hmem

/-- The minimum vertex is at most every vertex in the cycle -/
lemma cycleMinVertex_le {n : Nat} {G : SimpleGraph (Fin n)} {v : Fin n}
    (w : G.Walk v v) (hne : w ≠ SimpleGraph.Walk.nil) (u : Fin n) (hu : u ∈ w.support) :
    cycleMinVertex w ≤ u := by
  unfold cycleMinVertex cycleVerticesOfWalk
  have hsup_ne := SimpleGraph.Walk.support_ne_nil w
  have hhead := List.head_mem hsup_ne
  by_cases hlast : u = w.support.getLast hsup_ne
  · -- u is the last element, which equals the first element v
    rw [SimpleGraph.Walk.getLast_support] at hlast
    have hfirst : w.support.head hsup_ne = v := by
      cases w with
      | nil => exact absurd rfl hne
      | cons _ _ => simp [SimpleGraph.Walk.support_cons]
    rw [hlast, hfirst]
    exact foldl_min_le_init _ _
  · -- u is in support.dropLast
    have hu' : u ∈ w.support.dropLast := by
      rw [← List.dropLast_concat_getLast hsup_ne] at hu
      rw [List.mem_append, List.mem_singleton] at hu
      rcases hu with h | h
      · exact h
      · exact absurd h hlast
    have hle := foldl_min_le_mem (w.support.head hsup_ne) w.support.dropLast u hu'
    exact hle

/-- For a cycle, we can find two neighbors of the minimum vertex -/
lemma cycle_min_has_two_neighbors {n : Nat} {G : SimpleGraph (Fin n)} [DecidableEq (Fin n)]
    {v : Fin n} (w : G.Walk v v) (hw : w.IsCycle) :
    ∃ (a b : Fin n), a ≠ b ∧
      G.Adj (cycleMinVertex w) a ∧
      G.Adj (cycleMinVertex w) b ∧
      cycleMinVertex w < a ∧
      cycleMinVertex w < b := by
  let m := cycleMinVertex w
  have hm_mem := cycleMinVertex_mem_support w
  let w' := w.rotate hm_mem
  have hw'_cycle : w'.IsCycle := hw.rotate hm_mem
  let a := w'.snd
  let b := w'.penultimate
  use a, b
  have hab : a ≠ b := hw'_cycle.snd_ne_penultimate
  constructor
  · exact hab
  have hnil : ¬w'.Nil := hw'_cycle.not_nil
  have hadj_a : G.Adj m a := w'.adj_snd hnil
  have hadj_b : G.Adj b m := w'.adj_penultimate hnil
  constructor
  · exact hadj_a
  constructor
  · exact hadj_b.symm
  have ha_mem : a ∈ w'.support := SimpleGraph.Walk.getVert_mem_support w' 1
  have hb_mem : b ∈ w'.support := SimpleGraph.Walk.getVert_mem_support w' (w'.length - 1)
  have hsup_rot : w'.support.tail ~r w.support.tail := SimpleGraph.Walk.support_rotate w hm_mem
  have hfirst : w'.support.head (SimpleGraph.Walk.support_ne_nil w') = m := by
    have hne : w'.support ≠ [] := SimpleGraph.Walk.support_ne_nil w'
    match hw' : w' with
    | .nil => simp only [SimpleGraph.Walk.support, List.head_cons]; rfl
    | .cons _ _ => simp only [SimpleGraph.Walk.support, List.head_cons]; rfl
  have ha_mem_w : a ∈ w.support := by
    by_cases ha_eq_m : a = m
    · rw [ha_eq_m]; exact hm_mem
    · -- a is in w'.support but a ≠ m, so a is in the tail
      have ha_tail : a ∈ w'.support.tail := by
        have hne_supp : w'.support ≠ [] := SimpleGraph.Walk.support_ne_nil w'
        match hsupp : w'.support with
        | [] => exact absurd hsupp hne_supp
        | x :: xs =>
          have hx_eq_m : x = m := by
            have : w'.support.head hne_supp = x := by simp [hsupp]
            rw [← this]; exact hfirst
          simp only [List.tail_cons]
          have : a ∈ x :: xs := hsupp ▸ ha_mem
          simp only [List.mem_cons] at this
          rcases this with rfl | h
          · exact absurd (hx_eq_m ▸ rfl : a = m) ha_eq_m
          · exact h
      have := hsup_rot.mem_iff.mp ha_tail
      exact List.mem_of_mem_tail this
  have hb_mem_w : b ∈ w.support := by
    by_cases hb_eq_m : b = m
    · rw [hb_eq_m]; exact hm_mem
    · have hb_tail : b ∈ w'.support.tail := by
        have hne_supp : w'.support ≠ [] := SimpleGraph.Walk.support_ne_nil w'
        match hsupp : w'.support with
        | [] => exact absurd hsupp hne_supp
        | x :: xs =>
          have hx_eq_m : x = m := by
            have : w'.support.head hne_supp = x := by simp [hsupp]
            rw [← this]; exact hfirst
          simp only [List.tail_cons]
          have : b ∈ x :: xs := hsupp ▸ hb_mem
          simp only [List.mem_cons] at this
          rcases this with rfl | h
          · exact absurd (hx_eq_m ▸ rfl : b = m) hb_eq_m
          · exact h
      have := hsup_rot.mem_iff.mp hb_tail
      exact List.mem_of_mem_tail this
  have hle_a := cycleMinVertex_le w hw.ne_nil a ha_mem_w
  have hle_b := cycleMinVertex_le w hw.ne_nil b hb_mem_w
  have ha_ne_m : a ≠ m := hadj_a.ne.symm
  have hb_ne_m : b ≠ m := hadj_b.symm.ne.symm
  constructor
  · exact lt_of_le_of_ne hle_a ha_ne_m.symm
  · exact lt_of_le_of_ne hle_b hb_ne_m.symm

/-- For a cycle, interior vertices (0 < i < length) are different from the start vertex -/
lemma cycle_getVert_interior_ne_start {V : Type*} {G : SimpleGraph V} [DecidableEq V] {v : V}
    (w : G.Walk v v) (hw : w.IsCycle) (i : Nat) (hi_pos : 0 < i) (hi_lt : i < w.length) :
    w.getVert i ≠ v := by
  intro heq
  have hnodup : w.support.tail.Nodup := hw.support_nodup
  have hsup_len : w.support.length = w.length + 1 := w.length_support
  have htail_len : w.support.tail.length = w.length := by simp [List.length_tail, hsup_len]
  have hlen_pos : 0 < w.length := Nat.lt_trans hi_pos hi_lt
  match hsup : w.support with
  | [] => simp at hsup
  | x :: xs =>
    have htail_eq : w.support.tail = xs := by simp [hsup]
    have hxs_len : xs.length = w.length := by rw [← htail_eq, htail_len]
    have hi_bound : i - 1 < xs.length := by omega
    have hlen_bound : w.length - 1 < xs.length := by omega
    have hgetVert_eq : w.getVert i = w.support[i]'(by simp [hsup_len]; omega) :=
      w.getVert_eq_support_getElem (by omega)
    have hcons_len : (x :: xs).length = w.length + 1 := by simp only [List.length_cons, hxs_len]
    have hsupp_i : w.support[i]'(by simp [hsup_len]; omega) = xs[i - 1]'hi_bound := by
      simp only [hsup]
      have h := List.getElem_cons_succ x xs (i - 1) (by simp only [hcons_len]; omega)
      simp only [Nat.sub_add_cancel hi_pos] at h
      exact h
    have hv1 : xs[i - 1]'hi_bound = v := by rw [← hsupp_i, ← hgetVert_eq, heq]
    have hgetVert_len : w.getVert w.length = v := w.getVert_length
    have hsupp_last_eq : w.support[w.length]'(by simp [hsup_len]) = w.getVert w.length :=
      (w.getVert_eq_support_getElem (le_refl w.length)).symm
    have hsupp_last : w.support[w.length]'(by simp [hsup_len]) = xs[w.length - 1]'hlen_bound := by
      simp only [hsup]
      have h := List.getElem_cons_succ x xs (w.length - 1) (by simp only [hcons_len]; omega)
      simp only [Nat.sub_add_cancel hlen_pos] at h
      exact h
    have hv2 : xs[w.length - 1]'hlen_bound = v := by rw [← hsupp_last, hsupp_last_eq, hgetVert_len]
    have hidx_ne : i - 1 ≠ w.length - 1 := by omega
    rw [htail_eq] at hnodup
    have hinj := hnodup.getElem_inj_iff (hi := hi_bound) (hj := hlen_bound)
    rw [hv1, hv2] at hinj
    simp only [true_iff] at hinj
    exact hidx_ne hinj

/-! ## Helper Lemmas for Compact Girth Encoding Clause Extraction -/

/-- The pairs list for the girth encoding -/
def girthPairs (n : Nat) : List (Fin n × Fin n) :=
  List.flatten <| (List.finRange n).map fun i =>
    ((List.finRange n).filter (i < ·)).map fun j => (i, j)

/-- A pair (i, j) with i < j is in the pairs list -/
lemma mem_girthPairs {n : Nat} (i j : Fin n) (hij : i < j) : (i, j) ∈ girthPairs n := by
  unfold girthPairs
  simp only [List.mem_flatten, List.mem_map, List.mem_finRange, true_and]
  refine ⟨((List.finRange n).filter (i < ·)).map fun j' => (i, j'), ⟨i, rfl⟩, ?_⟩
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  exact ⟨j, hij, rfl⟩

/-- Any pair in girthPairs has first component less than second -/
lemma girthPairs_lt {n : Nat} {m d : Fin n} (hmem : (m, d) ∈ girthPairs n) : m < d := by
  unfold girthPairs at hmem
  simp only [List.mem_flatten, List.mem_map, List.mem_finRange, true_and] at hmem
  obtain ⟨l, ⟨i, rfl⟩, hmem'⟩ := hmem
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hmem'
  obtain ⟨j, hij, heq⟩ := hmem'
  cases heq
  exact hij

/-- Key property: foldl accumulating clauses preserves earlier clauses -/
lemma foldl_clause_accumulator_mono {α : Type*} (pairs : List α)
    (f : CNF (PropVar n) × Nat → α → CNF (PropVar n) × Nat)
    (hf : ∀ acc p, acc.1 ⊆ (f acc p).1)
    (init : CNF (PropVar n)) (initAux : Nat) :
    init ⊆ (pairs.foldl f (init, initAux)).1 := by
  induction pairs generalizing init initAux with
  | nil => exact List.Subset.refl _
  | cons p ps ih =>
    simp only [List.foldl_cons]
    have h1 := hf (init, initAux) p
    exact List.Subset.trans h1 (ih (f (init, initAux) p).1 (f (init, initAux) p).2)

/-- The girth encoding step function preserves clauses -/
lemma girthEncodeStep_mono (n g auxOffset : Nat) (acc : CNF (PropVar n) × Nat)
    (p : Fin n × Fin n) :
    let step := fun (accClauses, accAux) (i, j) =>
      let trackVerts := reachabilityVertices n i j
      if trackVerts.isEmpty then (accClauses, accAux)
      else
        let (pairClauses, pairAux) := encodeMinGirthCompactAux.encodePairGirth n g i j
            trackVerts (auxOffset + accAux)
        (accClauses ++ pairClauses, accAux + pairAux)
    acc.1 ⊆ (step acc p).1 := by
  intro step
  simp only [step]
  split_ifs
  · exact List.Subset.refl _
  · exact List.subset_append_left _ _

/-- Clauses from a processed pair are included in subsequent foldl results -/
lemma foldl_pair_clauses_preserved {n g : Nat} (pairs : List (Fin n × Fin n))
    (auxOffset : Nat) (init : CNF (PropVar n)) (initAux : Nat) :
    let step := fun (accClauses, accAux) (i, j) =>
      let trackVerts := reachabilityVertices n i j
      if trackVerts.isEmpty then (accClauses, accAux)
      else
        let (pairClauses, pairAux) := encodeMinGirthCompactAux.encodePairGirth n g i j
            trackVerts (auxOffset + accAux)
        (accClauses ++ pairClauses, accAux + pairAux)
    init ⊆ (pairs.foldl step (init, initAux)).1 := by
  intro step
  exact foldl_clause_accumulator_mono pairs step (girthEncodeStep_mono n g auxOffset) init initAux

/-- Helper for encoding_contains_pair_clauses: shows that processing a list of pairs
    preserves the property that (m,d)'s clauses end up in the result.

    Structural property: The encoding is built by foldl over pairs, where each step either:
    - Skips the pair (if trackVerts is empty)
    - Appends the pair's clauses (if trackVerts is nonempty)

    When (m,d) is reached (it's in the pairs list since m < d), its clauses are appended.
    All subsequent steps only append more clauses, never removing existing ones.
    Therefore (m,d)'s clauses end up in the final CNF. -/
lemma foldl_pair_inclusion {n g : Nat}
    (pairs : List (Fin n × Fin n)) (m d : Fin n) (hmem : (m, d) ∈ pairs)
    (htrack : (reachabilityVertices n m d).isEmpty = false)
    (auxOffset : Nat) (initClauses : CNF (PropVar n)) (initAux : Nat) :
    let step := fun (accClauses, accAux) (i, j) =>
      let trackVerts := reachabilityVertices n i j
      if trackVerts.isEmpty then (accClauses, accAux)
      else
        let (pairClauses, pairAux) := encodeMinGirthCompactAux.encodePairGirth n g i j
            trackVerts (auxOffset + accAux)
        (accClauses ++ pairClauses, accAux + pairAux)
    ∃ off, (encodeMinGirthCompactAux.encodePairGirth n g m d
        (reachabilityVertices n m d) off).1 ⊆ (pairs.foldl step (initClauses, initAux)).1 := by
  intro step
  induction pairs generalizing initClauses initAux with
  | nil => simp at hmem
  | cons p ps ih =>
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | htail
    · -- p = (m, d), this pair is processed now
      simp only [List.foldl_cons, step]
      rw [if_neg (Bool.eq_false_iff.mp htrack)]
      use auxOffset + initAux
      have hmono := @foldl_pair_clauses_preserved n g ps auxOffset
          (initClauses ++ (encodeMinGirthCompactAux.encodePairGirth n g m d
            (reachabilityVertices n m d) (auxOffset + initAux)).1)
          (initAux + (encodeMinGirthCompactAux.encodePairGirth n g m d
            (reachabilityVertices n m d) (auxOffset + initAux)).2)
      exact List.Subset.trans (List.subset_append_right _ _) hmono
    · -- p ≠ (m, d), recurse on tail
      simp only [List.foldl_cons, step]
      by_cases hp : (reachabilityVertices n p.1 p.2).isEmpty
      · -- p has empty trackVerts, skip it
        rw [if_pos hp]
        exact ih htail initClauses initAux
      · -- p has nonempty trackVerts, process it
        rw [if_neg hp]
        exact ih htail _ _

lemma encoding_contains_pair_clauses {n g : Nat} (hg : 3 < g)
    (m d : Fin n) (hmd : m < d)
    (htrack : (reachabilityVertices n m d).isEmpty = false) :
    ∃ auxStart, ∀ clause ∈ (encodeMinGirthCompactAux.encodePairGirth n g m d
        (reachabilityVertices n m d) auxStart).1,
      clause ∈ encodeMinGirthCompact n g := by
  have hmem := mem_girthPairs m d hmd
  unfold encodeMinGirthCompact encodeMinGirthCompactAux
  simp only [Nat.not_le.mpr hg, ↓reduceIte]
  have hpairs : List.flatten ((List.finRange n).map fun i =>
      ((List.finRange n).filter (i < ·)).map fun j => (i, j)) = girthPairs n := rfl
  rw [← hpairs] at hmem
  obtain ⟨off, hsub⟩ := foldl_pair_inclusion (girthPairs n) m d hmem htrack 0 [] 0
  use off
  intro clause hclause
  have heq : girthPairs n = List.flatten ((List.finRange n).map fun i =>
      ((List.finRange n).filter (i < ·)).map fun j => (i, j)) := rfl
  simp only [← heq, Nat.zero_add] at hsub ⊢
  exact hsub hclause

/-- Helper: foldl from (init, initAux) equals init ++ foldl from ([], initAux).
    The clause accumulation is independent of the initial clause list. -/
lemma foldl_clause_split' {n g : Nat} (auxOffset : Nat)
    (ps : List (Fin n × Fin n)) (init : List (Clause (PropVar n))) (initAux : Nat) :
    (ps.foldl
      (fun (accClauses, accAux) (i, j) =>
        let trackVerts := reachabilityVertices n i j
        if trackVerts.isEmpty then (accClauses, accAux)
        else
          let (pc, pa) := encodeMinGirthCompactAux.encodePairGirth n g i j
              trackVerts (auxOffset + accAux)
          (accClauses ++ pc, accAux + pa))
      (init, initAux)).1 =
    init ++ (ps.foldl
      (fun (accClauses, accAux) (i, j) =>
        let trackVerts := reachabilityVertices n i j
        if trackVerts.isEmpty then (accClauses, accAux)
        else
          let (pc, pa) := encodeMinGirthCompactAux.encodePairGirth n g i j
              trackVerts (auxOffset + accAux)
          (accClauses ++ pc, accAux + pa))
      ([], initAux)).1 := by
  induction ps generalizing init initAux with
  | nil => simp
  | cons q qs ihq =>
    simp only [List.foldl_cons]
    split_ifs with hq
    · exact ihq init initAux
    · let qc := (encodeMinGirthCompactAux.encodePairGirth n g q.1 q.2
          (reachabilityVertices n q.1 q.2) (auxOffset + initAux)).1
      let qa := (encodeMinGirthCompactAux.encodePairGirth n g q.1 q.2
          (reachabilityVertices n q.1 q.2) (auxOffset + initAux)).2
      calc (qs.foldl _ (init ++ qc, initAux + qa)).1
          = (init ++ qc) ++ (qs.foldl _ ([], initAux + qa)).1 := ihq (init ++ qc) (initAux + qa)
        _ = init ++ (qc ++ (qs.foldl _ ([], initAux + qa)).1) := by rw [List.append_assoc]
        _ = init ++ (qs.foldl _ (qc, initAux + qa)).1 := by rw [← ihq qc (initAux + qa)]

/-- Helper: foldl from ([], k) with offset (base + accAux) equals
    foldl from ([], 0) with offset (base + k + accAux).
    Shifting the starting aux by k is equivalent to shifting the base offset by k. -/
lemma foldl_aux_shift' {n g : Nat} (base : Nat)
    (ps : List (Fin n × Fin n)) (k : Nat) :
    (ps.foldl
      (fun (accClauses, accAux) (i, j) =>
        let trackVerts := reachabilityVertices n i j
        if trackVerts.isEmpty then (accClauses, accAux)
        else
          let (pc, pa) := encodeMinGirthCompactAux.encodePairGirth n g i j
              trackVerts (base + accAux)
          (accClauses ++ pc, accAux + pa))
      ([], k)).1 =
    (ps.foldl
      (fun (accClauses, accAux) (i, j) =>
        let trackVerts := reachabilityVertices n i j
        if trackVerts.isEmpty then (accClauses, accAux)
        else
          let (pc, pa) := encodeMinGirthCompactAux.encodePairGirth n g i j
              trackVerts (base + k + accAux)
          (accClauses ++ pc, accAux + pa))
      ([], 0)).1 := by
  suffices h : ∀ (initClauses : List (Clause (PropVar n))) (initL initR : Nat), initL = k + initR →
      (ps.foldl
        (fun (accClauses, accAux) (i, j) =>
          let trackVerts := reachabilityVertices n i j
          if trackVerts.isEmpty then (accClauses, accAux)
          else
            let (pc, pa) := encodeMinGirthCompactAux.encodePairGirth n g i j
                trackVerts (base + accAux)
            (accClauses ++ pc, accAux + pa))
        (initClauses, initL)).1 =
      (ps.foldl
        (fun (accClauses, accAux) (i, j) =>
          let trackVerts := reachabilityVertices n i j
          if trackVerts.isEmpty then (accClauses, accAux)
          else
            let (pc, pa) := encodeMinGirthCompactAux.encodePairGirth n g i j
                trackVerts (base + k + accAux)
            (accClauses ++ pc, accAux + pa))
        (initClauses, initR)).1 by
    exact h [] k 0 (Nat.add_zero k).symm
  intro initClauses initL initR hinv
  induction ps generalizing initClauses initL initR with
  | nil => simp
  | cons p ps' ihp =>
    simp only [List.foldl_cons]
    split_ifs with hp
    · exact ihp initClauses initL initR hinv
    · have hoff : base + initL = base + k + initR := by omega
      have hpc : (encodeMinGirthCompactAux.encodePairGirth n g p.1 p.2
            (reachabilityVertices n p.1 p.2) (base + initL)).1 =
          (encodeMinGirthCompactAux.encodePairGirth n g p.1 p.2
            (reachabilityVertices n p.1 p.2) (base + k + initR)).1 := by rw [hoff]
      have hpa : (encodeMinGirthCompactAux.encodePairGirth n g p.1 p.2
            (reachabilityVertices n p.1 p.2) (base + initL)).2 =
          (encodeMinGirthCompactAux.encodePairGirth n g p.1 p.2
            (reachabilityVertices n p.1 p.2) (base + k + initR)).2 := by rw [hoff]
      have hinv'' : initL + (encodeMinGirthCompactAux.encodePairGirth n g p.1 p.2
            (reachabilityVertices n p.1 p.2) (base + k + initR)).2 =
          k + (initR + (encodeMinGirthCompactAux.encodePairGirth n g p.1 p.2
            (reachabilityVertices n p.1 p.2) (base + k + initR)).2) := by omega
      rw [hpc, hpa]
      exact ihp
          (initClauses ++ (encodeMinGirthCompactAux.encodePairGirth n g p.1 p.2
            (reachabilityVertices n p.1 p.2) (base + k + initR)).1)
          (initL + (encodeMinGirthCompactAux.encodePairGirth n g p.1 p.2
            (reachabilityVertices n p.1 p.2) (base + k + initR)).2)
          (initR + (encodeMinGirthCompactAux.encodePairGirth n g p.1 p.2
            (reachabilityVertices n p.1 p.2) (base + k + initR)).2)
          hinv''

/-- Membership in foldl result with non-empty init: either in init or in foldl from empty.
    Key insight: the clauses generated depend only on the aux accumulator, not on clause accumulator.

    When x ∈ (ps.foldl step (init, initAux)).1 and x ∉ init, then x must be in the
    foldl result starting from ([], 0) with an adjusted base offset.

    Technical proof: the foldl accumulates clauses via ++, so if x ∉ init,
    it must come from some pair's encodePairGirth. The aux offset adjustment
    accounts for the initial accAux value. -/
lemma pair_foldl_mem_remove_init {n g : Nat}
    (ps : List (Fin n × Fin n)) (init : List (Clause (PropVar n)))
    (initAux baseAux : Nat) (x : Clause (PropVar n))
    (hx : x ∈ (ps.foldl
      (fun (acc : List (Clause (PropVar n)) × Nat) (p : Fin n × Fin n) =>
        let trackVerts := reachabilityVertices n p.1 p.2
        if trackVerts.isEmpty then (acc.1, acc.2)
        else
          let res := encodeMinGirthCompactAux.encodePairGirth n g p.1 p.2 trackVerts (baseAux + acc.2)
          (acc.1 ++ res.1, acc.2 + res.2))
      (init, initAux)).1)
    (hx_not_init : x ∉ init) :
    x ∈ (ps.foldl
      (fun (acc : List (Clause (PropVar n)) × Nat) (p : Fin n × Fin n) =>
        let trackVerts := reachabilityVertices n p.1 p.2
        if trackVerts.isEmpty then (acc.1, acc.2)
        else
          let res := encodeMinGirthCompactAux.encodePairGirth n g p.1 p.2 trackVerts (baseAux + initAux + acc.2)
          (acc.1 ++ res.1, acc.2 + res.2))
      ([], 0)).1 := by
  induction ps generalizing init initAux with
  | nil =>
    simp only [List.foldl_nil] at hx
    exact absurd hx hx_not_init
  | cons p ps ih =>
    simp only [List.foldl_cons] at hx ⊢
    cases htrack : (reachabilityVertices n p.1 p.2).isEmpty with
    | true =>
      simp only [htrack, ↓reduceIte] at hx ⊢
      exact ih init initAux hx hx_not_init
    | false =>
      simp only [htrack] at hx ⊢
      have hfe : (false = true) = False := by decide
      simp only [hfe, if_false, List.nil_append, Nat.zero_add, Nat.add_zero] at hx ⊢

      let pc := (encodeMinGirthCompactAux.encodePairGirth n g p.1 p.2
          (reachabilityVertices n p.1 p.2) (baseAux + initAux)).1
      let pa := (encodeMinGirthCompactAux.encodePairGirth n g p.1 p.2
          (reachabilityVertices n p.1 p.2) (baseAux + initAux)).2

      have hsplit1 := foldl_clause_split' (g := g) baseAux ps (init ++ pc) (initAux + pa)
      rw [hsplit1] at hx

      have hsplit2 := foldl_clause_split' (g := g) (baseAux + initAux) ps pc pa
      rw [hsplit2]

      cases List.mem_append.mp hx with
      | inl h_init_pc =>
        cases List.mem_append.mp h_init_pc with
        | inl h_init =>
          exact absurd h_init hx_not_init
        | inr h_pc =>
          exact List.mem_append.mpr (Or.inl h_pc)
      | inr h_rest =>
        have hshift := foldl_aux_shift' (g := g) baseAux ps (initAux + pa)
        rw [hshift] at h_rest
        have hshift2 := foldl_aux_shift' (g := g) (baseAux + initAux) ps pa
        rw [hshift2]
        simp only [Nat.add_assoc] at h_rest ⊢
        exact List.mem_append.mpr (Or.inr h_rest)

/-- Compute the accumulated aux offset for a specific pair (m, d) in the encoding.
    This is the total number of aux variables used by all pairs before (m, d) in the list. -/
def auxOffsetForPair {n : Nat} (g : Nat) (pairs : List (Fin n × Fin n)) (m d : Fin n) : Nat :=
  (pairs.takeWhile (· ≠ (m, d))).foldl
    (fun acc (i, j) =>
      let trackVerts := reachabilityVertices n i j
      if trackVerts.isEmpty then acc
      else acc + (g - 4) * trackVerts.length)
    0

/-- Helper: foldl from (init, initAux) equals init ++ foldl from ([], initAux).
    The clause accumulation is independent of the initial clause list. -/
lemma foldl_clause_split {n g : Nat} (auxOffset : Nat)
    (ps : List (Fin n × Fin n)) (init : List (Clause (PropVar n))) (initAux : Nat) :
    (ps.foldl
      (fun (accClauses, accAux) (i, j) =>
        let trackVerts := reachabilityVertices n i j
        if trackVerts.isEmpty then (accClauses, accAux)
        else
          let (pc, pa) := encodeMinGirthCompactAux.encodePairGirth n g i j
              trackVerts (auxOffset + accAux)
          (accClauses ++ pc, accAux + pa))
      (init, initAux)).1 =
    init ++ (ps.foldl
      (fun (accClauses, accAux) (i, j) =>
        let trackVerts := reachabilityVertices n i j
        if trackVerts.isEmpty then (accClauses, accAux)
        else
          let (pc, pa) := encodeMinGirthCompactAux.encodePairGirth n g i j
              trackVerts (auxOffset + accAux)
          (accClauses ++ pc, accAux + pa))
      ([], initAux)).1 := by
  induction ps generalizing init initAux with
  | nil => simp
  | cons q qs ihq =>
    simp only [List.foldl_cons]
    split_ifs with hq
    · exact ihq init initAux
    · -- After processing q, LHS starts from (init ++ qc, initAux + qa)
      let qc := (encodeMinGirthCompactAux.encodePairGirth n g q.1 q.2
          (reachabilityVertices n q.1 q.2) (auxOffset + initAux)).1
      let qa := (encodeMinGirthCompactAux.encodePairGirth n g q.1 q.2
          (reachabilityVertices n q.1 q.2) (auxOffset + initAux)).2
      calc (qs.foldl _ (init ++ qc, initAux + qa)).1
          = (init ++ qc) ++ (qs.foldl _ ([], initAux + qa)).1 := ihq (init ++ qc) (initAux + qa)
        _ = init ++ (qc ++ (qs.foldl _ ([], initAux + qa)).1) := by rw [List.append_assoc]
        _ = init ++ (qs.foldl _ (qc, initAux + qa)).1 := by rw [← ihq qc (initAux + qa)]

/-- Helper: foldl from ([], k) with offset (base + accAux) equals
    foldl from ([], 0) with offset (base + k + accAux).
    Shifting the starting aux by k is equivalent to shifting the base offset by k.

    Key insight: At each step i, both sides use the same effective offset (base + k + accumulated_aux),
    so they produce the same clauses. The difference in accumulated aux is compensated by the base offset. -/
lemma foldl_aux_shift {n g : Nat} (base : Nat)
    (ps : List (Fin n × Fin n)) (k : Nat) :
    (ps.foldl
      (fun (accClauses, accAux) (i, j) =>
        let trackVerts := reachabilityVertices n i j
        if trackVerts.isEmpty then (accClauses, accAux)
        else
          let (pc, pa) := encodeMinGirthCompactAux.encodePairGirth n g i j
              trackVerts (base + accAux)
          (accClauses ++ pc, accAux + pa))
      ([], k)).1 =
    (ps.foldl
      (fun (accClauses, accAux) (i, j) =>
        let trackVerts := reachabilityVertices n i j
        if trackVerts.isEmpty then (accClauses, accAux)
        else
          let (pc, pa) := encodeMinGirthCompactAux.encodePairGirth n g i j
              trackVerts (base + k + accAux)
          (accClauses ++ pc, accAux + pa))
      ([], 0)).1 := by
  suffices h : ∀ (initClauses : List (Clause (PropVar n))) (initL initR : Nat), initL = k + initR →
      (ps.foldl
        (fun (accClauses, accAux) (i, j) =>
          let trackVerts := reachabilityVertices n i j
          if trackVerts.isEmpty then (accClauses, accAux)
          else
            let (pc, pa) := encodeMinGirthCompactAux.encodePairGirth n g i j
                trackVerts (base + accAux)
            (accClauses ++ pc, accAux + pa))
        (initClauses, initL)).1 =
      (ps.foldl
        (fun (accClauses, accAux) (i, j) =>
          let trackVerts := reachabilityVertices n i j
          if trackVerts.isEmpty then (accClauses, accAux)
          else
            let (pc, pa) := encodeMinGirthCompactAux.encodePairGirth n g i j
                trackVerts (base + k + accAux)
            (accClauses ++ pc, accAux + pa))
        (initClauses, initR)).1 by
    exact h [] k 0 (Nat.add_zero k).symm
  intro initClauses initL initR hinv
  induction ps generalizing initClauses initL initR with
  | nil => simp
  | cons p ps' ihp =>
    simp only [List.foldl_cons]
    split_ifs with hp
    · -- trackVerts empty: skip this pair, apply IH
      exact ihp initClauses initL initR hinv
    · -- trackVerts non-empty: process pair with equal offsets
      have hoff : base + initL = base + k + initR := by omega
      have hpc : (encodeMinGirthCompactAux.encodePairGirth n g p.1 p.2
            (reachabilityVertices n p.1 p.2) (base + initL)).1 =
          (encodeMinGirthCompactAux.encodePairGirth n g p.1 p.2
            (reachabilityVertices n p.1 p.2) (base + k + initR)).1 := by rw [hoff]
      have hpa : (encodeMinGirthCompactAux.encodePairGirth n g p.1 p.2
            (reachabilityVertices n p.1 p.2) (base + initL)).2 =
          (encodeMinGirthCompactAux.encodePairGirth n g p.1 p.2
            (reachabilityVertices n p.1 p.2) (base + k + initR)).2 := by rw [hoff]
      have hinv' : initL + (encodeMinGirthCompactAux.encodePairGirth n g p.1 p.2
            (reachabilityVertices n p.1 p.2) (base + initL)).2 =
          k + (initR + (encodeMinGirthCompactAux.encodePairGirth n g p.1 p.2
            (reachabilityVertices n p.1 p.2) (base + k + initR)).2) := by
        simp only [hpa]; omega
      rw [hpc, hpa]
      have hinv'' : initL + (encodeMinGirthCompactAux.encodePairGirth n g p.1 p.2
            (reachabilityVertices n p.1 p.2) (base + k + initR)).2 =
          k + (initR + (encodeMinGirthCompactAux.encodePairGirth n g p.1 p.2
            (reachabilityVertices n p.1 p.2) (base + k + initR)).2) := by omega
      exact ihp
          (initClauses ++ (encodeMinGirthCompactAux.encodePairGirth n g p.1 p.2
            (reachabilityVertices n p.1 p.2) (base + k + initR)).1)
          (initL + (encodeMinGirthCompactAux.encodePairGirth n g p.1 p.2
            (reachabilityVertices n p.1 p.2) (base + k + initR)).2)
          (initR + (encodeMinGirthCompactAux.encodePairGirth n g p.1 p.2
            (reachabilityVertices n p.1 p.2) (base + k + initR)).2)
          hinv''

/-- The aux variable count from encodePairGirth is (g - 4) * trackVerts.length.
    This is independent of the auxStart parameter. -/
lemma encodePairGirth_aux_count {n g : Nat} (i j : Fin n) (trackVerts : List (Fin n)) (auxStart : Nat) :
    (encodeMinGirthCompactAux.encodePairGirth n g i j trackVerts auxStart).2 =
    (g - 4) * trackVerts.length := by
  unfold encodeMinGirthCompactAux.encodePairGirth
  by_cases hnum : g - 4 = 0
  · -- When numIterations = 0, returns (_, 0)
    simp only [hnum, ↓reduceIte, Nat.zero_mul]
  · -- When numIterations ≠ 0, returns (_, numIterations * auxPerIteration)
    simp only [hnum, ↓reduceIte]

/-- Reverse direction: any clause in the foldl result came from some pair.
    This is the key lemma for extracting which pair a clause came from. -/
lemma clause_from_foldl_pair {n g : Nat}
    (pairs : List (Fin n × Fin n)) (auxOffset : Nat) (clause : Clause (PropVar n))
    (hclause : clause ∈ (pairs.foldl
      (fun (accClauses, accAux) (i, j) =>
        let trackVerts := reachabilityVertices n i j
        if trackVerts.isEmpty then (accClauses, accAux)
        else
          let (pairClauses, pairAux) := encodeMinGirthCompactAux.encodePairGirth n g i j
              trackVerts (auxOffset + accAux)
          (accClauses ++ pairClauses, accAux + pairAux))
      ([], 0)).1) :
    ∃ (m d : Fin n), (m, d) ∈ pairs ∧ ¬(reachabilityVertices n m d).isEmpty ∧
      ∃ auxStart, clause ∈ (encodeMinGirthCompactAux.encodePairGirth n g m d
        (reachabilityVertices n m d) auxStart).1 := by
  induction pairs generalizing auxOffset with
  | nil => simp at hclause
  | cons p ps ih =>
    simp only [List.foldl_cons] at hclause
    cases htrack_dec : (reachabilityVertices n p.1 p.2).isEmpty with
    | true =>
      simp only [htrack_dec, ↓reduceIte] at hclause
      obtain ⟨m, d, hmem, hne, auxStart, hin⟩ := ih auxOffset hclause
      exact ⟨m, d, List.mem_cons_of_mem _ hmem, hne, auxStart, hin⟩
    | false =>
      simp only [htrack_dec] at hclause
      let pairClauses := (encodeMinGirthCompactAux.encodePairGirth n g p.1 p.2
          (reachabilityVertices n p.1 p.2) auxOffset).1
      let pairAux := (encodeMinGirthCompactAux.encodePairGirth n g p.1 p.2
          (reachabilityVertices n p.1 p.2) auxOffset).2
      by_cases hcp : clause ∈ pairClauses
      · -- Clause is from pair p
        exact ⟨p.1, p.2, List.Mem.head ps, by simp [htrack_dec], auxOffset, hcp⟩
      · -- clause ∉ pairClauses, must come from ps

        have hmem_rest : clause ∈ (ps.foldl
            (fun (accClauses, accAux) (i, j) =>
              let trackVerts := reachabilityVertices n i j
              if trackVerts.isEmpty then (accClauses, accAux)
              else
                let (pc, pa) := encodeMinGirthCompactAux.encodePairGirth n g i j
                    trackVerts (auxOffset + pairAux + accAux)
                (accClauses ++ pc, accAux + pa))
            ([], 0)).1 := by
          have hsplit := foldl_clause_split (g := g) auxOffset ps pairClauses pairAux
          have hfe : (false = true) = False := by decide
          simp only [hfe, if_false, List.nil_append, Nat.zero_add, Nat.add_zero] at hclause
          have hmem_append : clause ∈ pairClauses ++ (ps.foldl
              (fun (accClauses, accAux) (i, j) =>
                let trackVerts := reachabilityVertices n i j
                if trackVerts.isEmpty then (accClauses, accAux)
                else
                  let (pc, pa) := encodeMinGirthCompactAux.encodePairGirth n g i j
                      trackVerts (auxOffset + accAux)
                  (accClauses ++ pc, accAux + pa))
              ([], pairAux)).1 := by
            rw [← hsplit]
            exact hclause
          have hmem_from_pairAux : clause ∈ (ps.foldl
              (fun (accClauses, accAux) (i, j) =>
                let trackVerts := reachabilityVertices n i j
                if trackVerts.isEmpty then (accClauses, accAux)
                else
                  let (pc, pa) := encodeMinGirthCompactAux.encodePairGirth n g i j
                      trackVerts (auxOffset + accAux)
                  (accClauses ++ pc, accAux + pa))
              ([], pairAux)).1 := by
            cases List.mem_append.mp hmem_append with
            | inl h => exact absurd h hcp
            | inr h => exact h
          have hshift := foldl_aux_shift (g := g) auxOffset ps pairAux
          rw [hshift] at hmem_from_pairAux
          exact hmem_from_pairAux

        obtain ⟨m, d, hmem, hne, auxStart, hin⟩ := ih (auxOffset + pairAux) hmem_rest
        exact ⟨m, d, List.mem_cons_of_mem _ hmem, hne, auxStart, hin⟩

/-- For g = 4, the reachedVar in the final clause is specifically the edge variable.
    This characterization allows us to prove the edge is true from the path condition. -/
lemma encodePairGirth_g4_reachedVar_is_edge {n : Nat} (i j : Fin n) (hij : i < j)
    (trackVerts : List (Fin n)) (auxStart : Nat) (k : Fin n)
    (hk_mem : k ∈ trackVerts) (hik : i < k) :
    let edgeIJ := PropVar.edge i j hij
    let edgeJK := if hjk : j < k then PropVar.edge j k hjk
                  else if hkj : k < j then PropVar.edge k j hkj
                  else PropVar.aux 0
    let reachedVar := PropVar.edge i k hik
    [Literal.neg edgeIJ, Literal.neg edgeJK, Literal.neg reachedVar] ∈
      (encodeMinGirthCompactAux.encodePairGirth n 4 i j trackVerts auxStart).1 := by
  unfold encodeMinGirthCompactAux.encodePairGirth
  simp only [show (4 : Nat) - 4 = 0 from rfl, ↓reduceIte, List.mem_filterMap]
  use k
  constructor
  · exact hk_mem
  · simp only [hij, ↓reduceDIte, hik]

/-- Structure of the final clause in encodePairGirth for a specific vertex.
    The encoding generates a final clause [¬edge(i,j), ¬edge(j,k), ¬reached(k)]
    for each k in trackVerts.

    Proof sketch:
    - encodePairGirth generates final clauses via filterMap (g=4) or mapIdx (g>4)
    - For each k in trackVerts, there's a clause with structure:
      [¬edge(i,j), ¬edge(j,k), ¬reachedVar]
    - reachedVar is either edge(i,k)/edge(k,i) (g=4) or an aux variable (g>4)
-/
lemma encodePairGirth_has_final_clause {n g : Nat} (i j : Fin n) (hij : i < j)
    (trackVerts : List (Fin n)) (auxStart : Nat) (k : Fin n)
    (hk_mem : k ∈ trackVerts) :
    ∃ reachedVar : PropVar n,
      let edgeIJ := PropVar.edge i j hij
      let edgeJK := if hjk : j < k then PropVar.edge j k hjk
                    else if hkj : k < j then PropVar.edge k j hkj
                    else PropVar.aux 0
      [Literal.neg edgeIJ, Literal.neg edgeJK, Literal.neg reachedVar] ∈
        (encodeMinGirthCompactAux.encodePairGirth n g i j trackVerts auxStart).1 := by
  unfold encodeMinGirthCompactAux.encodePairGirth
  simp only
  by_cases hnum : g - 4 = 0
  · -- Case: g = 4, final clauses via filterMap
    simp only [hnum, ↓reduceIte, List.mem_filterMap]
    let reachedK : PropVar n :=
      if hik : i < k then .edge i k hik
      else if hki : k < i then .edge k i hki
      else .aux 0
    use reachedK
    use k
    constructor
    · exact hk_mem
    · simp only [hij, ↓reduceDIte, reachedK]
  · -- Case: g > 4, final clauses via mapIdx + flatten in (iterClauses ++ finalClauses)
    simp only [hnum, ↓reduceIte]
    obtain ⟨kIdx, hkIdx_bound, hkIdx_eq⟩ := List.getElem_of_mem hk_mem
    have hnum_pos : g - 4 ≠ 0 := hnum
    let numIterations := g - 4
    let auxPerIteration := trackVerts.length
    let reachedK : PropVar n := .aux (auxStart + (numIterations - 1) * auxPerIteration + kIdx)
    use reachedK
    apply List.mem_append_right
    rw [List.mem_flatten]
    refine ⟨?_, ?_, ?_⟩
    · -- The list containing our clause
      exact [[Literal.neg (PropVar.edge i j hij),
              Literal.neg (if hjk : j < k then PropVar.edge j k hjk
                           else if hkj : k < j then PropVar.edge k j hkj
                           else PropVar.aux 0),
              Literal.neg reachedK]]
    · -- Show this list is in the mapIdx result
      rw [List.mem_mapIdx]
      refine ⟨kIdx, hkIdx_bound, ?_⟩
      simp only [hkIdx_eq, hij, ↓reduceDIte, reachedK, numIterations, auxPerIteration]
    · -- Show our clause is in this list
      simp only [List.mem_singleton]

/-- Clause evaluation: if all literals are false, clause evaluates to false -/
lemma clause_eval_false_of_all_lit_false {n : Nat} (σ : Assignment n)
    (clause : Clause (PropVar n))
    (h : ∀ lit ∈ clause, Literal.eval σ lit = false) :
    Clause.eval σ clause = false := by
  unfold Clause.eval
  simp only [List.any_eq_false, Bool.not_eq_true]
  exact h

/-- Implication clause semantics: if [¬p, q] is satisfied and p is true, then q is true -/
lemma implication_clause_semantics {n : Nat} (σ : Assignment n)
    (p q : PropVar n)
    (hclause_sat : Clause.eval σ [Literal.neg p, Literal.pos q] = true)
    (hp : σ p = true) : σ q = true := by
  unfold Clause.eval at hclause_sat
  simp only [List.any_cons, List.any_nil, Bool.or_false] at hclause_sat
  unfold Literal.eval Literal.neg Literal.pos at hclause_sat
  simp only [hp] at hclause_sat
  cases hq : σ q
  · -- Case σ q = false
    simp only [hq] at hclause_sat
    exact absurd hclause_sat Bool.false_ne_true
  · -- Case σ q = true
    rfl

/-- Helper: membership in init is preserved through foldl with append -/
lemma mem_foldl_append_of_mem_init {α β : Type*} (l : List β) (f : β → List α)
    (init : List α) (x : α) (hx : x ∈ init) :
    x ∈ l.foldl (fun acc elem => acc ++ f elem) init := by
  induction l generalizing init with
  | nil => exact hx
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    apply ih
    exact List.mem_append_left _ hx

/-- Helper: membership is preserved in foldl with append-based function -/
lemma mem_foldl_append_of_mem {α β : Type*} (l : List β) (f : β → List α)
    (init : List α) (x : α) (b : β) (hb : b ∈ l) (hx : x ∈ f b) :
    x ∈ l.foldl (fun acc elem => acc ++ f elem) init := by
  induction l generalizing init with
  | nil => simp at hb
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb_tl
    · apply mem_foldl_append_of_mem_init
      exact List.mem_append_right init hx
    · exact ih (init ++ f hd) hb_tl

/-- Helper: foldl append distributes -/
lemma foldl_append_init {α β : Type*} (l : List β) (f : β → List α) (init : List α) :
    l.foldl (fun acc elem => acc ++ f elem) init =
    init ++ l.foldl (fun acc elem => acc ++ f elem) [] := by
  induction l generalizing init with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.nil_append]
    rw [ih (init ++ f hd), ih (f hd), List.append_assoc]

/-- Reverse direction: if x is in the foldl result with empty init, it came from some element -/
lemma mem_of_mem_foldl_append {α β : Type*} (l : List β) (f : β → List α)
    (x : α) (hx : x ∈ l.foldl (fun acc elem => acc ++ f elem) []) :
    ∃ b ∈ l, x ∈ f b := by
  induction l with
  | nil => simp at hx
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.nil_append] at hx
    rw [foldl_append_init] at hx
    cases List.mem_append.mp hx with
    | inl hfhd => exact ⟨hd, List.Mem.head _, hfhd⟩
    | inr htl =>
      obtain ⟨b, hb_mem, hx_fb⟩ := ih htl
      exact ⟨b, List.Mem.tail _ hb_mem, hx_fb⟩

/-- For g > 4, the encoding contains carryover clauses that propagate reachability.
    This lemma states that for iteration iter and vertex k at index kIdx:
    [¬getReachedVar(iter, kIdx), getReachedVar(iter+1, kIdx)] is in the encoding. -/
lemma encodePairGirth_has_carryover_clause {n g : Nat} (i j : Fin n)
    (trackVerts : List (Fin n)) (auxStart : Nat) (iter : Nat)
    (hiter : iter < g - 4) (kIdx : Nat) (hkIdx : kIdx < trackVerts.length) :
    let auxPerIteration := trackVerts.length
    let getReachedVar := fun (t : Nat) (idx : Nat) =>
      if t = 0 then
        match trackVerts[idx]? with
        | some k =>
          if hik : i < k then PropVar.edge i k hik
          else if hki : k < i then PropVar.edge k i hki
          else PropVar.aux 0
        | none => PropVar.aux 0
      else PropVar.aux (auxStart + (t - 1) * auxPerIteration + idx)
    [Literal.neg (getReachedVar iter kIdx), Literal.pos (getReachedVar (iter + 1) kIdx)] ∈
      (encodeMinGirthCompactAux.encodePairGirth n g i j trackVerts auxStart).1 := by
  unfold encodeMinGirthCompactAux.encodePairGirth
  simp only
  have hnum : g - 4 ≠ 0 := by omega
  simp only [hnum, ↓reduceIte]
  apply List.mem_append_left
  let numIterations := g - 4
  let auxPerIteration := trackVerts.length
  let genIterClauses := fun (it : Nat) =>
    (trackVerts.mapIdx (fun kIdx' k =>
      let reachedPrev :=
        if it = 0 then
          match trackVerts[kIdx']? with
          | some k' =>
            if hik : i < k' then PropVar.edge i k' hik
            else if hki : k' < i then PropVar.edge k' i hki
            else PropVar.aux 0
          | none => PropVar.aux 0
        else PropVar.aux (auxStart + (it - 1) * auxPerIteration + kIdx')
      let reachedNew := PropVar.aux (auxStart + it * auxPerIteration + kIdx')
      let c1 := [Literal.neg reachedPrev, Literal.pos reachedNew]
      let c2s := (trackVerts.mapIdx (fun lIdx l =>
        if l = k then []
        else
          let reachedL :=
            if it = 0 then
              match trackVerts[lIdx]? with
              | some l' =>
                if hil : i < l' then PropVar.edge i l' hil
                else if hli : l' < i then PropVar.edge l' i hli
                else PropVar.aux 0
              | none => PropVar.aux 0
            else PropVar.aux (auxStart + (it - 1) * auxPerIteration + lIdx)
          let edgeKL :=
            if hkl : k < l then PropVar.edge k l hkl
            else if hlk : l < k then PropVar.edge l k hlk
            else PropVar.aux 0
          [[Literal.neg edgeKL, Literal.neg reachedL, Literal.pos reachedNew]])).flatten
      [c1] ++ c2s)).flatten

  have hiter_in_range : iter ∈ List.range numIterations := List.mem_range.mpr hiter


  let targetClause := [Literal.neg (
    if iter = 0 then
      match trackVerts[kIdx]? with
      | some k =>
        if hik : i < k then PropVar.edge i k hik
        else if hki : k < i then PropVar.edge k i hki
        else PropVar.aux 0
      | none => PropVar.aux 0
    else PropVar.aux (auxStart + (iter - 1) * auxPerIteration + kIdx)),
    Literal.pos (PropVar.aux (auxStart + iter * auxPerIteration + kIdx))]

  have hclause_in_gen : targetClause ∈ genIterClauses iter := by
    simp only [genIterClauses]
    rw [List.mem_flatten]
    have hkIdx_in : kIdx < trackVerts.length := hkIdx
    let k := trackVerts[kIdx]'hkIdx_in
    let reachedPrev :=
      if iter = 0 then
        match trackVerts[kIdx]? with
        | some k' =>
          if hik : i < k' then PropVar.edge i k' hik
          else if hki : k' < i then PropVar.edge k' i hki
          else PropVar.aux 0
        | none => PropVar.aux 0
      else PropVar.aux (auxStart + (iter - 1) * auxPerIteration + kIdx)
    let reachedNew : PropVar n := PropVar.aux (auxStart + iter * auxPerIteration + kIdx)
    let c1 := [Literal.neg reachedPrev, Literal.pos reachedNew]
    let c2s := (trackVerts.mapIdx (fun lIdx l =>
      if l = k then []
      else
        let reachedL :=
          if iter = 0 then
            match trackVerts[lIdx]? with
            | some l' =>
              if hil : i < l' then PropVar.edge i l' hil
              else if hli : l' < i then PropVar.edge l' i hli
              else PropVar.aux 0
            | none => PropVar.aux 0
          else PropVar.aux (auxStart + (iter - 1) * auxPerIteration + lIdx)
        let edgeKL :=
          if hkl : k < l then PropVar.edge k l hkl
          else if hlk : l < k then PropVar.edge l k hlk
          else PropVar.aux 0
        [[Literal.neg edgeKL, Literal.neg reachedL, Literal.pos reachedNew]])).flatten
    let innerList := [c1] ++ c2s
    refine ⟨innerList, ?_, ?_⟩
    · -- Show innerList is in mapIdx result
      rw [List.mem_mapIdx]
      exact ⟨kIdx, hkIdx_in, rfl⟩
    · -- Show targetClause is in innerList ([c1] ++ c2s)
      simp only [List.mem_append, List.mem_singleton, innerList, c1, targetClause, reachedPrev, reachedNew]
      left
      trivial

  exact mem_foldl_append_of_mem (List.range numIterations) genIterClauses [] targetClause
    iter hiter_in_range hclause_in_gen

/-- CNF satisfaction implies all clauses are satisfied -/
lemma cnf_eval_clause_true {n : Nat} (σ : Assignment n) (cnf : CNF (PropVar n))
    (hsat : CNF.eval σ cnf = true) (clause : Clause (PropVar n)) (hcl : clause ∈ cnf) :
    Clause.eval σ clause = true := by
  unfold CNF.eval at hsat
  simp only [List.all_eq_true] at hsat
  exact hsat clause hcl

/-- For g > 4, the reachedVar from encodePairGirth_has_final_clause is an aux variable
    at a specific position determined by the iteration count and vertex index.
    This lemma gives the explicit structure of the returned variable. -/
lemma encodePairGirth_g5_reachedVar_is_aux {n g : Nat} (i j : Fin n) (hij : i < j)
    (trackVerts : List (Fin n)) (auxStart : Nat) (k : Fin n)
    (hk_mem : k ∈ trackVerts) (hg5 : g > 4) :
    ∃ (kIdx : Nat) (hkIdx : kIdx < trackVerts.length), trackVerts[kIdx]'hkIdx = k ∧
      let numIterations := g - 4
      let auxPerIteration := trackVerts.length
      let reachedVar := PropVar.aux (auxStart + (numIterations - 1) * auxPerIteration + kIdx)
      let edgeIJ := PropVar.edge i j hij
      let edgeJK := if hjk : j < k then PropVar.edge j k hjk
                    else if hkj : k < j then PropVar.edge k j hkj
                    else PropVar.aux 0
      [Literal.neg edgeIJ, Literal.neg edgeJK, Literal.neg reachedVar] ∈
        (encodeMinGirthCompactAux.encodePairGirth n g i j trackVerts auxStart).1 := by
  obtain ⟨kIdx, hkIdx_bound, hkIdx_eq⟩ := List.getElem_of_mem hk_mem
  use kIdx, hkIdx_bound
  refine ⟨hkIdx_eq, ?_⟩
  unfold encodeMinGirthCompactAux.encodePairGirth
  have hnum_ne : g - 4 ≠ 0 := by omega
  simp only [hnum_ne, ↓reduceIte]
  apply List.mem_append_right
  rw [List.mem_flatten]
  refine ⟨_, ?_, List.mem_singleton.mpr rfl⟩
  rw [List.mem_mapIdx]
  refine ⟨kIdx, hkIdx_bound, ?_⟩
  simp only [hkIdx_eq, hij, ↓reduceDIte]

/-- Propagation semantics: For g > 4, if c is reachable from m in path_len steps
    with all edges true in σ, and the CNF is satisfied, then the final reachability
    variable for c (at iteration numIterations = g - 4) is true.

    This is the core semantic correctness lemma for the Kirchweger-Szeider encoding.
    The encoding uses:
    - Initial reachability: reached[k]_0 = edge(m, k)
    - Carryover clauses: [¬reached[k]_t, reached[k]_{t+1}] for each t
    - Extension clauses: [¬edge(k,l), ¬reached[l]_t, reached[k]_{t+1}] for each l ≠ k

    The proof proceeds by strong induction on the path length:
    - Base: For path_len = 1, edge(m, c) is true, and carryover propagates to all iterations
    - Step: For path_len > 1, use induction on intermediate vertices and extension clauses -/
lemma propagation_forces_reachability {n g : Nat} (σ : Assignment n)
    (hsat : CNF.eval σ (encodeMinGirthCompact n g) = true)
    (m d c : Fin n) (trackVerts : List (Fin n)) (auxStart : Nat)
    (htrack_eq : trackVerts = reachabilityVertices n m d)
    (hclauses_in : ∀ clause ∈ (encodeMinGirthCompactAux.encodePairGirth n g m d trackVerts auxStart).1,
        clause ∈ encodeMinGirthCompact n g)
    (hg5 : g > 4)
    (hc_track : c ∈ trackVerts)
    (path_len : Nat) (hpath_len_bound : path_len ≤ g - 3)
    (path : List (Fin n))
    (hpath_length : path.length = path_len + 1)
    (hpath_head : path.head? = some m)
    (hpath_last : path.getLast? = some c)
    (hd_notin : d ∉ path)
    (hpath_adj : ∀ i (hi : i + 1 < path.length),
        (PropGraph.fromAssignment σ).toSimpleGraph.Adj path[i] path[i + 1])
    (hpath_gt_m : ∀ i, 1 ≤ i → (hi : i < path.length) → m < path[i])
    (reachedVar : PropVar n)
    (hreachedVar : ∃ kIdx : Nat, ∃ hkIdx : kIdx < trackVerts.length,
        trackVerts[kIdx]'hkIdx = c ∧
        reachedVar = PropVar.aux (auxStart + (g - 4 - 1) * trackVerts.length + kIdx)) :
    σ reachedVar = true := by

  obtain ⟨cIdx, hcIdx, hcIdx_eq, hreachedVar_eq⟩ := hreachedVar

  let numIterations := g - 4
  let auxPerIteration := trackVerts.length

  let getReachedVar := fun (t : Nat) (idx : Nat) =>
    if t = 0 then
      match trackVerts[idx]? with
      | some k =>
        if hik : m < k then PropVar.edge m k hik
        else if hki : k < m then PropVar.edge k m hki
        else PropVar.aux 0
      | none => PropVar.aux 0
    else PropVar.aux (auxStart + (t - 1) * auxPerIteration + idx)



  have hpath_len_ge_1 : path_len ≥ 1 := by
    have hc_track' := hc_track
    rw [htrack_eq] at hc_track'
    unfold reachabilityVertices at hc_track'
    simp only [List.mem_filter, List.mem_finRange, true_and, ne_eq,
               Bool.and_eq_true, decide_eq_true_eq] at hc_track'
    have hc_ne_m : c ≠ m := hc_track'.1.2
    have hlen_ge_2 : path.length ≥ 2 := by
      by_contra hlt
      push_neg at hlt
      match path with
      | [] =>
        exact Option.noConfusion hpath_head
      | [x] =>
        simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hpath_head hpath_last
        rw [← hpath_head, ← hpath_last] at hc_ne_m
        exact hc_ne_m rfl
      | _ :: _ :: _ =>
        simp only [List.length_cons] at hlt
        omega
    omega


  have hgetReached_eq : getReachedVar numIterations cIdx = reachedVar := by
    show (if numIterations = 0 then _ else PropVar.aux (auxStart + (numIterations - 1) * auxPerIteration + cIdx)) = reachedVar
    have hnum_ne_0 : numIterations ≠ 0 := by simp only [numIterations]; omega
    simp only [hnum_ne_0, ↓reduceIte]
    simp only [hreachedVar_eq, numIterations, auxPerIteration]

  rw [← hgetReached_eq]


  have hbound : path_len - 1 ≤ numIterations := by
    simp only [numIterations]
    omega


  have hreach_helper : ∀ (k : Nat) (hk_bound : k ≤ path_len) (v : Fin n) (vIdx : Nat)
      (hvIdx : vIdx < trackVerts.length),
      trackVerts[vIdx]'hvIdx = v →
      v ∈ trackVerts →
      k ≥ 1 →
      path[k]'(by omega) = v →
      σ (getReachedVar (k - 1) vIdx) = true := by
    intro k hk_bound
    induction k using Nat.strongRecOn with
    | _ k' ih =>
      intro v vIdx hvIdx hvIdx_eq hv_track hk_ge1 hpathk_eq
      match hk' : k' with
      | 1 =>
        have hpath0_m : path[0]'(by omega) = m := by
          rw [List.head?_eq_getElem?] at hpath_head
          rw [List.getElem?_eq_getElem (by omega : 0 < path.length)] at hpath_head
          exact Option.some_inj.mp hpath_head
        have hadj_0_1 : (PropGraph.fromAssignment σ).toSimpleGraph.Adj
            (path[0]'(by omega)) (path[1]'(by omega)) :=
          hpath_adj 0 (by omega)
        rw [hpath0_m, hpathk_eq] at hadj_0_1
        have hmv : m < v := by
          rw [htrack_eq] at hv_track
          unfold reachabilityVertices at hv_track
          simp only [List.mem_filter, List.mem_finRange, true_and, ne_eq,
                     Bool.and_eq_true, decide_eq_true_eq] at hv_track
          exact hv_track.1.1
        have hedge_mv : σ (.edge m v hmv) = true := PropGraph_edge_true_of_adj σ hmv hadj_0_1
        have hget0 : getReachedVar 0 vIdx = PropVar.edge m v hmv := by
          simp only [getReachedVar, ↓reduceIte]
          rw [List.getElem?_eq_getElem hvIdx]
          simp only [hvIdx_eq, hmv, ↓reduceDIte]
        rw [hget0]
        exact hedge_mv
      | k'' + 2 =>
        have hk''_bound : k'' + 1 < path.length := by omega
        let pred := path[k'' + 1]'hk''_bound
        have hpred_gt_m : m < pred := hpath_gt_m (k'' + 1) (by omega) hk''_bound
        have hpred_ne_d : pred ≠ d := by
          intro heq
          have hmem : pred ∈ path := List.getElem_mem hk''_bound
          rw [heq] at hmem
          exact hd_notin hmem
        have hpred_track : pred ∈ trackVerts := by
          rw [htrack_eq]
          unfold reachabilityVertices
          simp only [List.mem_filter, List.mem_finRange, true_and, ne_eq,
                     Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨hpred_gt_m, (ne_of_lt hpred_gt_m).symm⟩, hpred_ne_d⟩
        obtain ⟨predIdx, hpredIdx, hpredIdx_eq⟩ := List.getElem_of_mem hpred_track
        have hpred_reached : σ (getReachedVar k'' predIdx) = true := by
          have hk''1_bound : k'' + 1 ≤ path_len := by omega
          have hih := ih (k'' + 1) (by omega) hk''1_bound pred predIdx hpredIdx hpredIdx_eq
            hpred_track (by omega) rfl
          simp only at hih
          exact hih
        have hadj_pred_v : (PropGraph.fromAssignment σ).toSimpleGraph.Adj pred v := by
          have h := hpath_adj (k'' + 1) (by omega : k'' + 1 + 1 < path.length)
          simp only [← hpathk_eq]
          exact h
        have hv_ne_pred : v ≠ pred := by
          have hadj_symm := (PropGraph.fromAssignment σ).toSimpleGraph.symm hadj_pred_v
          exact (PropGraph.fromAssignment σ).toSimpleGraph.ne_of_adj hadj_symm
        have hk''_lt_num : k'' < numIterations := by
          simp only [numIterations]
          omega
        by_cases hvp : v < pred
        · -- v < pred case
          have hedge_vp : σ (.edge v pred hvp) = true := by
            have hsymm := (PropGraph.fromAssignment σ).toSimpleGraph.symm hadj_pred_v
            exact PropGraph_edge_true_of_adj σ hvp hsymm
          have hext_clause : [Literal.neg (.edge v pred hvp),
                              Literal.neg (getReachedVar k'' predIdx),
                              Literal.pos (getReachedVar (k'' + 1) vIdx)] ∈
              (encodeMinGirthCompactAux.encodePairGirth n g m d trackVerts auxStart).1 := by
            simp only [encodeMinGirthCompactAux.encodePairGirth]
            have hnum : g - 4 ≠ 0 := by omega
            simp only [hnum, ↓reduceIte]
            apply List.mem_append_left
            let auxPerIteration := trackVerts.length
            let genIterClauses := fun (it : Nat) =>
              (trackVerts.mapIdx (fun kIdx' k' =>
                let reachedPrev :=
                  if it = 0 then
                    match trackVerts[kIdx']? with
                    | some kv =>
                      if hik : m < kv then PropVar.edge m kv hik
                      else if hki : kv < m then PropVar.edge kv m hki
                      else PropVar.aux 0
                    | none => PropVar.aux 0
                  else PropVar.aux (auxStart + (it - 1) * auxPerIteration + kIdx')
                let reachedNew := PropVar.aux (auxStart + it * auxPerIteration + kIdx')
                let c1 := [Literal.neg reachedPrev, Literal.pos reachedNew]
                let c2s := (trackVerts.mapIdx (fun lIdx l =>
                  if l = k' then []
                  else
                    let reachedL :=
                      if it = 0 then
                        match trackVerts[lIdx]? with
                        | some lv =>
                          if hil : m < lv then PropVar.edge m lv hil
                          else if hli : lv < m then PropVar.edge lv m hli
                          else PropVar.aux 0
                        | none => PropVar.aux 0
                      else PropVar.aux (auxStart + (it - 1) * auxPerIteration + lIdx)
                    let edgeKL :=
                      if hkl : k' < l then PropVar.edge k' l hkl
                      else if hlk : l < k' then PropVar.edge l k' hlk
                      else PropVar.aux 0
                    [[Literal.neg edgeKL, Literal.neg reachedL, Literal.pos reachedNew]])).flatten
                [c1] ++ c2s)).flatten
            have hiter_in_range : k'' ∈ List.range numIterations := List.mem_range.mpr hk''_lt_num
            have hclause_in_gen : [Literal.neg (.edge v pred hvp),
                Literal.neg (getReachedVar k'' predIdx),
                Literal.pos (getReachedVar (k'' + 1) vIdx)] ∈ genIterClauses k'' := by
              simp only [genIterClauses]
              rw [List.mem_flatten]
              let reachedNew : PropVar n := PropVar.aux (auxStart + k'' * auxPerIteration + vIdx)
              let c2s := (trackVerts.mapIdx (fun lIdx l =>
                if l = v then []
                else
                  let reachedL :=
                    if k'' = 0 then
                      match trackVerts[lIdx]? with
                      | some lv =>
                        if hil : m < lv then PropVar.edge m lv hil
                        else if hli : lv < m then PropVar.edge lv m hli
                        else PropVar.aux 0
                      | none => PropVar.aux 0
                    else PropVar.aux (auxStart + (k'' - 1) * auxPerIteration + lIdx)
                  let edgeKL :=
                    if hkl : v < l then PropVar.edge v l hkl
                    else if hlk : l < v then PropVar.edge l v hlk
                    else PropVar.aux 0
                  [[Literal.neg edgeKL, Literal.neg reachedL, Literal.pos reachedNew]])).flatten
              let reachedPrev :=
                if k'' = 0 then
                  match trackVerts[vIdx]? with
                  | some kv =>
                    if hik : m < kv then PropVar.edge m kv hik
                    else if hki : kv < m then PropVar.edge kv m hki
                    else PropVar.aux 0
                  | none => PropVar.aux 0
                else PropVar.aux (auxStart + (k'' - 1) * auxPerIteration + vIdx)
              let c1 := [Literal.neg reachedPrev, Literal.pos reachedNew]
              let innerList := [c1] ++ c2s
              refine ⟨innerList, ?_, ?_⟩
              · -- innerList is in the mapIdx result at index vIdx
                rw [List.mem_mapIdx]
                refine ⟨vIdx, hvIdx, ?_⟩
                simp only [innerList, c1, c2s, reachedPrev, reachedNew, hvIdx_eq]
              · -- The extension clause is in innerList = [c1] ++ c2s
                simp only [List.mem_append, innerList]
                right
                simp only [c2s]
                rw [List.mem_flatten]
                have hpred_ne_v : pred ≠ v := hv_ne_pred.symm
                let extClause := [Literal.neg (.edge v pred hvp),
                    Literal.neg (getReachedVar k'' predIdx),
                    Literal.pos reachedNew]
                refine ⟨[extClause], ?_, ?_⟩
                · -- [[extClause]] is generated at index predIdx
                  rw [List.mem_mapIdx]
                  refine ⟨predIdx, hpredIdx, ?_⟩
                  simp only [hpredIdx_eq, hpred_ne_v, ↓reduceIte, extClause, reachedNew]
                  simp only [hvp, ↓reduceDIte, getReachedVar]
                  split_ifs with h0
                  · -- k'' = 0 case
                    rw [List.getElem?_eq_getElem hpredIdx]
                  · -- k'' > 0 case
                    rfl
                · -- extClause ∈ [extClause]
                  simp only [List.mem_singleton, extClause, reachedNew, getReachedVar]
                  have h_succ_ne : k'' + 1 ≠ 0 := Nat.succ_ne_zero k''
                  simp only [h_succ_ne, ↓reduceIte, Nat.add_sub_cancel]
                  rfl
            exact mem_foldl_append_of_mem (List.range numIterations) genIterClauses []
              _ k'' hiter_in_range hclause_in_gen
          have hext_sat : Clause.eval σ [Literal.neg (.edge v pred hvp),
                              Literal.neg (getReachedVar k'' predIdx),
                              Literal.pos (getReachedVar (k'' + 1) vIdx)] = true :=
            cnf_eval_clause_true σ (encodeMinGirthCompact n g) hsat _ (hclauses_in _ hext_clause)
          simp only [Clause.eval, List.any_eq_true, Literal.eval] at hext_sat
          have : σ (getReachedVar (k'' + 1) vIdx) = true := by
            rcases hext_sat with ⟨lit, hlit_mem, hlit_eval⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hlit_mem
            rcases hlit_mem with rfl | rfl | rfl
            · -- lit = Literal.neg (.edge v pred hvp): contradiction with hedge_vp
              simp only [Literal.neg, beq_iff_eq, hedge_vp] at hlit_eval
              exact Bool.noConfusion hlit_eval
            · -- lit = Literal.neg (getReachedVar k'' predIdx): contradiction with hpred_reached
              simp only [Literal.neg, beq_iff_eq, hpred_reached] at hlit_eval
              exact Bool.noConfusion hlit_eval
            · -- lit = Literal.pos (getReachedVar (k'' + 1) vIdx): this is what we want
              simp only [Literal.pos, beq_iff_eq] at hlit_eval
              exact hlit_eval
          exact this
        · -- pred < v case
          push_neg at hvp
          have hpv : pred < v := by
            rcases Nat.lt_trichotomy pred.val v.val with h | h | h
            · exact h
            · exact absurd (Fin.ext h) hv_ne_pred.symm
            · exact absurd h (Nat.not_lt.mpr hvp)
          have hedge_pv : σ (.edge pred v hpv) = true := PropGraph_edge_true_of_adj σ hpv hadj_pred_v
          have hext_clause : [Literal.neg (.edge pred v hpv),
                              Literal.neg (getReachedVar k'' predIdx),
                              Literal.pos (getReachedVar (k'' + 1) vIdx)] ∈
              (encodeMinGirthCompactAux.encodePairGirth n g m d trackVerts auxStart).1 := by
            simp only [encodeMinGirthCompactAux.encodePairGirth]
            have hnum : g - 4 ≠ 0 := by omega
            simp only [hnum, ↓reduceIte]
            apply List.mem_append_left
            let auxPerIteration := trackVerts.length
            let genIterClauses := fun (it : Nat) =>
              (trackVerts.mapIdx (fun kIdx' k' =>
                let reachedPrev :=
                  if it = 0 then
                    match trackVerts[kIdx']? with
                    | some kv =>
                      if hik : m < kv then PropVar.edge m kv hik
                      else if hki : kv < m then PropVar.edge kv m hki
                      else PropVar.aux 0
                    | none => PropVar.aux 0
                  else PropVar.aux (auxStart + (it - 1) * auxPerIteration + kIdx')
                let reachedNew := PropVar.aux (auxStart + it * auxPerIteration + kIdx')
                let c1 := [Literal.neg reachedPrev, Literal.pos reachedNew]
                let c2s := (trackVerts.mapIdx (fun lIdx l =>
                  if l = k' then []
                  else
                    let reachedL :=
                      if it = 0 then
                        match trackVerts[lIdx]? with
                        | some lv =>
                          if hil : m < lv then PropVar.edge m lv hil
                          else if hli : lv < m then PropVar.edge lv m hli
                          else PropVar.aux 0
                        | none => PropVar.aux 0
                      else PropVar.aux (auxStart + (it - 1) * auxPerIteration + lIdx)
                    let edgeKL :=
                      if hkl : k' < l then PropVar.edge k' l hkl
                      else if hlk : l < k' then PropVar.edge l k' hlk
                      else PropVar.aux 0
                    [[Literal.neg edgeKL, Literal.neg reachedL, Literal.pos reachedNew]])).flatten
                [c1] ++ c2s)).flatten
            have hiter_in_range : k'' ∈ List.range numIterations := List.mem_range.mpr hk''_lt_num
            have hclause_in_gen : [Literal.neg (.edge pred v hpv),
                Literal.neg (getReachedVar k'' predIdx),
                Literal.pos (getReachedVar (k'' + 1) vIdx)] ∈ genIterClauses k'' := by
              simp only [genIterClauses]
              rw [List.mem_flatten]
              let reachedNew : PropVar n := PropVar.aux (auxStart + k'' * auxPerIteration + vIdx)
              let c2s := (trackVerts.mapIdx (fun lIdx l =>
                if l = v then []
                else
                  let reachedL :=
                    if k'' = 0 then
                      match trackVerts[lIdx]? with
                      | some lv =>
                        if hil : m < lv then PropVar.edge m lv hil
                        else if hli : lv < m then PropVar.edge lv m hli
                        else PropVar.aux 0
                      | none => PropVar.aux 0
                    else PropVar.aux (auxStart + (k'' - 1) * auxPerIteration + lIdx)
                  let edgeKL :=
                    if hkl : v < l then PropVar.edge v l hkl
                    else if hlk : l < v then PropVar.edge l v hlk
                    else PropVar.aux 0
                  [[Literal.neg edgeKL, Literal.neg reachedL, Literal.pos reachedNew]])).flatten
              let reachedPrev :=
                if k'' = 0 then
                  match trackVerts[vIdx]? with
                  | some kv =>
                    if hik : m < kv then PropVar.edge m kv hik
                    else if hki : kv < m then PropVar.edge kv m hki
                    else PropVar.aux 0
                  | none => PropVar.aux 0
                else PropVar.aux (auxStart + (k'' - 1) * auxPerIteration + vIdx)
              let c1 := [Literal.neg reachedPrev, Literal.pos reachedNew]
              let innerList := [c1] ++ c2s
              refine ⟨innerList, ?_, ?_⟩
              · -- innerList is in the mapIdx result at index vIdx
                rw [List.mem_mapIdx]
                refine ⟨vIdx, hvIdx, ?_⟩
                simp only [innerList, c1, c2s, reachedPrev, reachedNew, hvIdx_eq]
              · -- The extension clause is in innerList = [c1] ++ c2s
                simp only [List.mem_append, innerList]
                right
                simp only [c2s]
                rw [List.mem_flatten]
                have hpred_ne_v : pred ≠ v := hv_ne_pred.symm
                let extClause := [Literal.neg (.edge pred v hpv),
                    Literal.neg (getReachedVar k'' predIdx),
                    Literal.pos reachedNew]
                refine ⟨[extClause], ?_, ?_⟩
                · -- [[extClause]] is generated at index predIdx
                  rw [List.mem_mapIdx]
                  refine ⟨predIdx, hpredIdx, ?_⟩
                  simp only [hpredIdx_eq, hpred_ne_v, ↓reduceIte, extClause, reachedNew]
                  have hv_not_lt_pred : ¬(v < pred) := Nat.not_lt.mpr (Nat.le_of_lt hpv)
                  simp only [hv_not_lt_pred, ↓reduceDIte, hpv, getReachedVar]
                  split_ifs with h0
                  · -- k'' = 0 case
                    rw [List.getElem?_eq_getElem hpredIdx]
                  · -- k'' > 0 case
                    rfl
                · -- extClause ∈ [extClause]
                  simp only [List.mem_singleton, extClause, reachedNew, getReachedVar]
                  have h_succ_ne : k'' + 1 ≠ 0 := Nat.succ_ne_zero k''
                  simp only [h_succ_ne, ↓reduceIte, Nat.add_sub_cancel]
                  rfl
            exact mem_foldl_append_of_mem (List.range numIterations) genIterClauses []
              _ k'' hiter_in_range hclause_in_gen
          have hext_sat : Clause.eval σ [Literal.neg (.edge pred v hpv),
                              Literal.neg (getReachedVar k'' predIdx),
                              Literal.pos (getReachedVar (k'' + 1) vIdx)] = true :=
            cnf_eval_clause_true σ (encodeMinGirthCompact n g) hsat _ (hclauses_in _ hext_clause)
          simp only [Clause.eval, List.any_eq_true, Literal.eval] at hext_sat
          have : σ (getReachedVar (k'' + 1) vIdx) = true := by
            rcases hext_sat with ⟨lit, hlit_mem, hlit_eval⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hlit_mem
            rcases hlit_mem with rfl | rfl | rfl
            · -- lit = Literal.neg (.edge pred v hpv): contradiction with hedge_pv
              simp only [Literal.neg, beq_iff_eq, hedge_pv] at hlit_eval
              exact Bool.noConfusion hlit_eval
            · -- lit = Literal.neg (getReachedVar k'' predIdx): contradiction with hpred_reached
              simp only [Literal.neg, beq_iff_eq, hpred_reached] at hlit_eval
              exact Bool.noConfusion hlit_eval
            · -- lit = Literal.pos (getReachedVar (k'' + 1) vIdx): this is what we want
              simp only [Literal.pos, beq_iff_eq] at hlit_eval
              exact hlit_eval
          exact this

  have hreached_base : σ (getReachedVar (path_len - 1) cIdx) = true := by
    have hc_eq : path[path_len]'(by omega) = c := by
      rw [List.getLast?_eq_getElem?] at hpath_last
      have hsimp : path.length - 1 = path_len := by omega
      rw [hsimp] at hpath_last
      rw [List.getElem?_eq_getElem (by omega : path_len < path.length)] at hpath_last
      exact Option.some_inj.mp hpath_last
    exact hreach_helper path_len (Nat.le_refl _) c cIdx hcIdx hcIdx_eq hc_track hpath_len_ge_1 hc_eq

  suffices h : ∀ t, path_len - 1 ≤ t → t ≤ numIterations →
      σ (getReachedVar t cIdx) = true by
    exact h numIterations hbound (Nat.le_refl numIterations)

  intro t ht_lower ht_upper
  induction t with
  | zero =>
    have hpl_eq_1 : path_len = 1 := by omega
    simp only [hpl_eq_1] at hreached_base
    exact hreached_base
  | succ t' ih =>
    by_cases hcase : t' + 1 ≤ path_len - 1
    · -- t' + 1 = path_len - 1, so this is the base case
      have heq : t' + 1 = path_len - 1 := by omega
      rw [heq]
      exact hreached_base
    · -- t' ≥ path_len - 1, use carryover from t' to t' + 1
      push_neg at hcase
      have ht'_lower : path_len - 1 ≤ t' := by omega
      have ht'_upper : t' ≤ numIterations := by omega
      have ht'_lt_num : t' < numIterations := by omega
      have ih_result := ih ht'_lower ht'_upper

      have hcarryover_in : [Literal.neg (getReachedVar t' cIdx), Literal.pos (getReachedVar (t' + 1) cIdx)] ∈
          (encodeMinGirthCompactAux.encodePairGirth n g m d trackVerts auxStart).1 := by
        have hlemma := encodePairGirth_has_carryover_clause m d trackVerts auxStart t' ht'_lt_num cIdx hcIdx
        simp only [getReachedVar, auxPerIteration]
        exact hlemma
      have hcarryover_sat : Clause.eval σ [Literal.neg (getReachedVar t' cIdx), Literal.pos (getReachedVar (t' + 1) cIdx)] = true := by
        apply cnf_eval_clause_true σ (encodeMinGirthCompact n g) hsat
        exact hclauses_in _ hcarryover_in
      exact implication_clause_semantics σ (getReachedVar t' cIdx) (getReachedVar (t' + 1) cIdx) hcarryover_sat ih_result

/-- Key semantic property: The compact encoding forbids short cycles.
    If the CNF is satisfied and edges (m,d), (d,c) exist with c reachable from m
    in ≤ g-3 steps (not through d), then the final clause is falsified. -/
lemma compact_encoding_forbids_short_cycle {n g : Nat} (σ : Assignment n)
    (hsat : CNF.eval σ (encodeMinGirthCompact n g) = true)
    (hg : 3 < g) (m d c : Fin n) (hmd : m < d) (hc_track : c ∈ reachabilityVertices n m d)
    (hedge_md : σ (.edge m d hmd) = true)
    (hedge_dc : (∃ h : c < d, σ (.edge c d h) = true) ∨ (∃ h : d < c, σ (.edge d c h) = true))
    (hpath_len : ∃ (path_len : Nat), path_len ≤ g - 3 ∧
      ∃ (path : List (Fin n)), path.length = path_len + 1 ∧ path.head? = some m ∧
        path.getLast? = some c ∧ d ∉ path ∧
        (∀ i (hi : i + 1 < path.length),
          (PropGraph.fromAssignment σ).toSimpleGraph.Adj
            (path[i]'(Nat.lt_of_succ_lt hi)) (path[i+1]'hi)) ∧
        (∀ i, 1 ≤ i → (hi : i < path.length) → m < path[i])) :
    False := by
  /-
  Semantic Proof:

  The encoding generates a final clause for pair (m, d) and vertex c:
    [¬edge(m,d), ¬edge(d,c), ¬reached_{g-4}(c)]

  We show all three literals evaluate to false under σ, contradicting that the
  clause is satisfied.

  The proof proceeds by:
  1. Extracting the path and establishing its properties
  2. Showing that the reachability variable for c must be true via propagation
  3. Combining with edge facts to show the final clause is falsified
  -/
  obtain ⟨path_len, hpath_len_bound, path, hpath_length, hpath_head, hpath_last, hd_notin, hpath_adj, hpath_gt_m⟩ :=
    hpath_len
  let trackVerts := reachabilityVertices n m d
  have htrack_nonempty : trackVerts ≠ [] := List.ne_nil_of_mem hc_track
  have hc_ne_m : c ≠ m := by
    unfold reachabilityVertices at hc_track
    simp only [List.mem_filter, List.mem_finRange, true_and, ne_eq, Bool.and_eq_true,
               decide_eq_true_eq] at hc_track
    exact hc_track.1.2
  have hc_gt_m : m < c := by
    unfold reachabilityVertices at hc_track
    simp only [List.mem_filter, List.mem_finRange, true_and, ne_eq, Bool.and_eq_true,
               decide_eq_true_eq] at hc_track
    exact hc_track.1.1
  have hg_ge_4 : g ≥ 4 := Nat.lt_iff_add_one_le.mp hg

  have htrack_ne : (reachabilityVertices n m d).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff]
    exact htrack_nonempty

  obtain ⟨auxStart, hclauses_in⟩ := encoding_contains_pair_clauses hg m d hmd htrack_ne




  by_cases hg4 : g = 4

  case pos =>
    let reachedVar := PropVar.edge m c hc_gt_m
    have hfinal_in_pair := encodePairGirth_g4_reachedVar_is_edge m d hmd
        (reachabilityVertices n m d) auxStart c hc_track hc_gt_m

    let edgeIJ := PropVar.edge m d hmd
    let edgeJK := if hjk : d < c then PropVar.edge d c hjk
                  else if hkj : c < d then PropVar.edge c d hkj
                  else PropVar.aux 0
    let finalClause := [Literal.neg edgeIJ, Literal.neg edgeJK, Literal.neg reachedVar]
    have hfinal_in_encoding : finalClause ∈ encodeMinGirthCompact n g := by
      subst hg4
      exact hclauses_in _ hfinal_in_pair

    have hfinal_sat := cnf_eval_clause_true σ _ hsat finalClause hfinal_in_encoding

    have hlit1_false : Literal.eval σ (Literal.neg edgeIJ) = false := by
      unfold Literal.eval Literal.neg edgeIJ
      simp only [hedge_md]
      rfl

    have hlit2_false : Literal.eval σ (Literal.neg edgeJK) = false := by
      unfold Literal.eval Literal.neg edgeJK
      rcases hedge_dc with ⟨hcd, hedge_cd⟩ | ⟨hdc, hedge_dc'⟩
      · have hnotdc : ¬(d < c) := Nat.not_lt.mpr (Nat.le_of_lt hcd)
        simp only [hnotdc, ↓reduceDIte, hcd, hedge_cd]
        rfl
      · simp only [hdc, ↓reduceDIte, hedge_dc']
        rfl

    have hlit3_false : Literal.eval σ (Literal.neg reachedVar) = false := by
      have hpath_len_bound_g4 : path_len ≤ 1 := by
        calc path_len ≤ g - 3 := hpath_len_bound
           _ = 4 - 3 := by rw [hg4]
           _ = 1 := rfl
      have hpath_len_ge_2 : path.length ≥ 2 := by
        by_contra hlt
        push_neg at hlt
        match hlen : path.length with
        | 0 =>
          simp only [List.length_eq_zero_iff] at hlen
          subst hlen
          simp at hpath_head
        | 1 =>
          cases path with
          | nil => simp at hlen
          | cons x rest =>
            simp only [List.length_cons, Nat.succ.injEq] at hlen
            simp only [List.length_eq_zero_iff] at hlen
            subst hlen
            simp only [List.head?_cons, Option.some.injEq] at hpath_head
            simp only [List.getLast?_singleton, Option.some.injEq] at hpath_last
            subst hpath_head hpath_last
            exact hc_ne_m rfl
        | n + 2 => omega
      have hpath_len_ge_1 : path_len ≥ 1 := by omega
      have hpath_len_eq_1 : path_len = 1 := Nat.le_antisymm hpath_len_bound_g4 hpath_len_ge_1
      have hpath_len_eq_2 : path.length = 2 := by omega
      have hadj_mc : (PropGraph.fromAssignment σ).toSimpleGraph.Adj m c := by
        cases hpath : path with
        | nil =>
          simp only [hpath, List.length_nil] at hpath_len_eq_2
          omega
        | cons x rest =>
          cases hrest : rest with
          | nil =>
            simp only [hpath, hrest, List.length_cons, List.length_nil] at hpath_len_eq_2
            omega
          | cons y rest' =>
            have hrest_empty : rest' = [] := by
              simp only [hpath, hrest, List.length_cons] at hpath_len_eq_2
              have hlen : rest'.length = 0 := by omega
              exact List.length_eq_zero_iff.mp hlen
            have hx_eq_m : x = m := by
              simp only [hpath, List.head?_cons, Option.some.injEq] at hpath_head
              exact hpath_head
            have hy_eq_c : y = c := by
              simp only [hpath, hrest, hrest_empty, List.getLast?_cons_cons,
                         List.getLast?_singleton, Option.some.injEq] at hpath_last
              exact hpath_last
            have hidx : 0 + 1 < path.length := by simp [hpath, hrest]
            have hadj := hpath_adj 0 hidx
            simp only [hpath, hrest, List.getElem_cons_zero,
                       List.getElem_cons_succ] at hadj
            rw [hx_eq_m, hy_eq_c] at hadj
            exact hadj
      have hreached_true : σ reachedVar = true :=
        PropGraph_edge_true_of_adj σ hc_gt_m hadj_mc
      unfold Literal.eval Literal.neg
      simp only [hreached_true]
      rfl

    have hfinal_false : Clause.eval σ finalClause = false := by
      apply clause_eval_false_of_all_lit_false
      intro lit hlit
      simp only [finalClause, List.mem_cons, List.mem_nil_iff, or_false] at hlit
      rcases hlit with rfl | rfl | rfl
      · exact hlit1_false
      · exact hlit2_false
      · exact hlit3_false

    rw [hfinal_false] at hfinal_sat
    exact Bool.false_ne_true hfinal_sat

  case neg =>
    have hg_gt_4 : g > 4 := Nat.lt_of_le_of_ne hg_ge_4 (Ne.symm hg4)

    obtain ⟨cIdx, hcIdx, hcIdx_eq, hfinal_in_pair⟩ := encodePairGirth_g5_reachedVar_is_aux m d hmd
        trackVerts auxStart c hc_track hg_gt_4
    let reachedVar : PropVar n := PropVar.aux (auxStart + (g - 4 - 1) * trackVerts.length + cIdx)

    let edgeIJ := PropVar.edge m d hmd
    let edgeJK := if hjk : d < c then PropVar.edge d c hjk
                  else if hkj : c < d then PropVar.edge c d hkj
                  else PropVar.aux 0
    let finalClause := [Literal.neg edgeIJ, Literal.neg edgeJK, Literal.neg reachedVar]
    have hfinal_in_encoding : finalClause ∈ encodeMinGirthCompact n g := hclauses_in _ hfinal_in_pair

    have hfinal_sat := cnf_eval_clause_true σ _ hsat finalClause hfinal_in_encoding

    have hlit1_false : Literal.eval σ (Literal.neg edgeIJ) = false := by
      unfold Literal.eval Literal.neg edgeIJ
      simp only [hedge_md]
      rfl

    have hlit2_false : Literal.eval σ (Literal.neg edgeJK) = false := by
      unfold Literal.eval Literal.neg edgeJK
      rcases hedge_dc with ⟨hcd, hedge_cd⟩ | ⟨hdc, hedge_dc'⟩
      · have hnotdc : ¬(d < c) := Nat.not_lt.mpr (Nat.le_of_lt hcd)
        simp only [hnotdc, ↓reduceDIte, hcd, hedge_cd]
        rfl
      · simp only [hdc, ↓reduceDIte, hedge_dc']
        rfl

    have hlit3_false : Literal.eval σ (Literal.neg reachedVar) = false := by
      have hreached_true : σ reachedVar = true := by

        by_cases hpl1 : path_len = 1
        · -- Direct edge case: path = [m, c], edge(m, c) is true
          have hpath_eq_2 : path.length = 2 := by omega
          have hidx : 0 + 1 < path.length := by omega
          have hadj_mc := hpath_adj 0 hidx
          have hp0 : path[0] = m := by
            have hhead := hpath_head
            simp only [List.head?_eq_getElem?, List.getElem?_eq_some_iff] at hhead
            exact hhead.2
          have hp1 : path[1] = c := by
            have hlast := hpath_last
            simp only [List.getLast?_eq_getElem?, List.getElem?_eq_some_iff] at hlast
            have hlen : path.length - 1 = 1 := by omega
            simp only [hlen] at hlast
            exact hlast.2
          rw [hp0, hp1] at hadj_mc
          have hedge_mc := PropGraph_edge_true_of_adj σ hc_gt_m hadj_mc
          exact propagation_forces_reachability σ hsat m d c trackVerts auxStart
            (Eq.refl _) hclauses_in hg_gt_4 hc_track path_len hpath_len_bound path hpath_length
            hpath_head hpath_last hd_notin hpath_adj hpath_gt_m reachedVar ⟨cIdx, hcIdx, hcIdx_eq, rfl⟩
        · -- Multi-hop case: path_len ≥ 2
          exact propagation_forces_reachability σ hsat m d c trackVerts auxStart
            (Eq.refl _) hclauses_in hg_gt_4 hc_track path_len hpath_len_bound path hpath_length
            hpath_head hpath_last hd_notin hpath_adj hpath_gt_m reachedVar ⟨cIdx, hcIdx, hcIdx_eq, rfl⟩
      unfold Literal.eval Literal.neg
      simp only [hreached_true]
      rfl

    have hfinal_false : Clause.eval σ finalClause = false := by
      apply clause_eval_false_of_all_lit_false
      intro lit hlit
      simp only [finalClause, List.mem_cons, List.mem_nil_iff, or_false] at hlit
      rcases hlit with rfl | rfl | rfl
      · exact hlit1_false
      · exact hlit2_false
      · exact hlit3_false

    rw [hfinal_false] at hfinal_sat
    exact Bool.false_ne_true hfinal_sat

/-- Soundness: If compact CNF is satisfied, graph has girth at least g -/
theorem encodeMinGirthCompact_sound {n g : Nat} (σ : Assignment n)
    (hsat : CNF.eval σ (encodeMinGirthCompact n g) = true) :
    Constraint.GirthAtLeast (PropGraph.fromAssignment σ).toSimpleGraph g := by
  intro v w hw_cycle
  by_contra hlt
  push_neg at hlt
  have hlen_ge := cycle_length_ge_three hw_cycle
  by_cases hg : g ≤ 3
  · omega
  push_neg at hg
  let G := (PropGraph.fromAssignment σ).toSimpleGraph
  let m := cycleMinVertex w
  obtain ⟨a, b, hab_ne, hadj_a, hadj_b, hlt_a, hlt_b⟩ :=
    cycle_min_has_two_neighbors w hw_cycle
  have hm_mem := cycleMinVertex_mem_support w
  let w' := w.rotate hm_mem
  have hw'_cycle : w'.IsCycle := hw_cycle.rotate hm_mem
  have hw'_len : w'.length = w.length := by
    show (w.rotate hm_mem).length = w.length
    simp only [SimpleGraph.Walk.rotate, SimpleGraph.Walk.length_append]
    have h := SimpleGraph.Walk.take_spec w hm_mem
    conv_rhs => rw [← h, SimpleGraph.Walk.length_append]
    omega
  have hlen_lt : w.length < g := hlt
  have hlen_ge3 : 3 ≤ w.length := hlen_ge
  let d := w'.penultimate
  have hd_eq : d = w'.getVert (w'.length - 1) := rfl
  have hnil : ¬w'.Nil := hw'_cycle.not_nil
  have hadj_dm : G.Adj d m := w'.adj_penultimate hnil
  have hd_ne_m : d ≠ m := by
    have hd_pos : 0 < w'.length - 1 := by omega
    have hd_lt : w'.length - 1 < w'.length := by omega
    exact cycle_getVert_interior_ne_start w' hw'_cycle (w'.length - 1) hd_pos hd_lt
  have hd_mem_w' : d ∈ w'.support := SimpleGraph.Walk.getVert_mem_support w' (w'.length - 1)
  have hd_gt_m : m < d := by
    have hd_mem_w : d ∈ w.support := by
      have hsup_rot := SimpleGraph.Walk.support_rotate w hm_mem
      have hne_supp' := SimpleGraph.Walk.support_ne_nil w'
      have hhead_m : w'.support.head hne_supp' = m := by
        match hw' : w' with
        | .nil => simp [SimpleGraph.Walk.support]; rfl
        | .cons _ _ => simp [SimpleGraph.Walk.support]; rfl
      have hd_tail' : d ∈ w'.support.tail := by
        match hsup : w'.support with
        | [] => exact absurd hsup hne_supp'
        | y :: ys =>
          simp only [List.tail_cons]
          have hd_mem : d ∈ y :: ys := hsup ▸ hd_mem_w'
          simp only [List.mem_cons] at hd_mem
          rcases hd_mem with heq | h
          · have hy_head : y = w'.support.head hne_supp' := by simp [hsup]
            rw [hy_head, hhead_m] at heq
            exact absurd heq hd_ne_m
          · exact h
      have := hsup_rot.mem_iff.mp hd_tail'
      exact List.mem_of_mem_tail this
    exact lt_of_le_of_ne (cycleMinVertex_le w hw_cycle.ne_nil d hd_mem_w) hd_ne_m.symm
  have hm_lt_d : m < d := hd_gt_m
  let c := w'.getVert (w'.length - 2)
  have hc_pos : 0 < w'.length - 2 := by omega
  have hc_lt : w'.length - 2 < w'.length := by omega
  have hc_ne_m : c ≠ m := cycle_getVert_interior_ne_start w' hw'_cycle (w'.length - 2) hc_pos hc_lt
  have hadj_cd : G.Adj c d := by
    have hi : w'.length - 2 < w'.length := by omega
    have hadj_consec : G.Adj (w'.getVert (w'.length - 2)) (w'.getVert (w'.length - 2 + 1)) :=
      w'.adj_getVert_succ hi
    have heq_idx : w'.length - 2 + 1 = w'.length - 1 := by omega
    simp only [heq_idx] at hadj_consec
    exact hadj_consec
  have hc_ne_d : c ≠ d := hadj_cd.ne
  have hc_mem_w' : c ∈ w'.support := SimpleGraph.Walk.getVert_mem_support w' (w'.length - 2)
  have hc_gt_m : m < c := by
    have hc_mem_w : c ∈ w.support := by
      have hsup_rot := SimpleGraph.Walk.support_rotate w hm_mem
      have hne_supp' := SimpleGraph.Walk.support_ne_nil w'
      have hhead_m : w'.support.head hne_supp' = m := by
        match hw' : w' with
        | .nil => simp [SimpleGraph.Walk.support]; rfl
        | .cons _ _ => simp [SimpleGraph.Walk.support]; rfl
      have hc_tail' : c ∈ w'.support.tail := by
        match hsup : w'.support with
        | [] => exact absurd hsup hne_supp'
        | y :: ys =>
          simp only [List.tail_cons]
          have hc_mem : c ∈ y :: ys := hsup ▸ hc_mem_w'
          simp only [List.mem_cons] at hc_mem
          rcases hc_mem with heq | h
          · have hy_head : y = w'.support.head hne_supp' := by simp [hsup]
            rw [hy_head, hhead_m] at heq
            exact absurd heq hc_ne_m
          · exact h
      have := hsup_rot.mem_iff.mp hc_tail'
      exact List.mem_of_mem_tail this
    exact lt_of_le_of_ne (cycleMinVertex_le w hw_cycle.ne_nil c hc_mem_w) hc_ne_m.symm
  have hc_mem_trackVerts : c ∈ reachabilityVertices n m d := by
    unfold reachabilityVertices
    rw [List.mem_filter]
    constructor
    · exact List.mem_finRange c
    · simp only [decide_eq_true_eq, ne_eq, Bool.and_eq_true]
      exact ⟨⟨hc_gt_m, hc_ne_m⟩, hc_ne_d⟩
  have hedge_md : σ (.edge m d hm_lt_d) = true := by
    have hadj_md := hadj_dm.symm
    rw [PropGraph_adj_iff_edge] at hadj_md
    simp only [dif_pos hm_lt_d] at hadj_md
    exact hadj_md
  have hc_lt_d_or_d_lt_c : c < d ∨ d < c := by
    rcases Nat.lt_trichotomy c.val d.val with h | h | h
    · left; exact h
    · exact absurd (Fin.ext h) hc_ne_d
    · right; exact h
  have hedge_dc_exists : (∃ h : c < d, σ (.edge c d h) = true) ∨
                         (∃ h : d < c, σ (.edge d c h) = true) := by
    rcases hc_lt_d_or_d_lt_c with hcd | hdc
    · left; refine ⟨hcd, ?_⟩
      have hadj_dc := hadj_cd.symm
      rw [PropGraph_adj_iff_edge] at hadj_dc
      split_ifs at hadj_dc with h1
      · exact absurd h1 (Nat.lt_asymm hcd)
      · exact hadj_dc
    · right; refine ⟨hdc, ?_⟩
      rw [PropGraph_adj_iff_edge] at hadj_cd
      split_ifs at hadj_cd with h1
      · exact absurd h1 (Nat.lt_asymm hdc)
      · exact hadj_cd
  have hpath_exists : ∃ (path_len : Nat), path_len ≤ g - 3 ∧
      ∃ (path : List (Fin n)), path.length = path_len + 1 ∧ path.head? = some m ∧
        path.getLast? = some c ∧ d ∉ path ∧
        (∀ i (hi : i + 1 < path.length),
          G.Adj (path[i]'(Nat.lt_of_succ_lt hi)) (path[i+1]'hi)) ∧
        (∀ i, 1 ≤ i → (hi : i < path.length) → m < path[i]) := by
    use w'.length - 2
    constructor
    · -- w'.length - 2 ≤ g - 3 because w'.length < g and w'.length ≥ 3
      omega
    · -- Construct the path as a list of vertices
      let path := (List.range (w'.length - 1)).map (fun i => w'.getVert i)
      use path
      constructor
      · -- path.length = w'.length - 2
        simp only [path, List.length_map, List.length_range]
        omega
      constructor
      · -- path.head? = some m
        simp only [path, List.head?_map]
        have hrange_ne : List.range (w'.length - 1) ≠ [] := by
          simp only [List.range_eq_nil, ne_eq]
          omega
        rw [List.head?_eq_head hrange_ne]
        simp only [Option.map_some, List.head_range hrange_ne]
        have hstart : w'.getVert 0 = m := SimpleGraph.Walk.getVert_zero w'
        rw [hstart]
      constructor
      · -- path.getLast? = some c
        simp only [path, List.getLast?_map]
        have hrange_ne : List.range (w'.length - 1) ≠ [] := by
          simp only [List.range_eq_nil, ne_eq]
          omega
        rw [List.getLast?_eq_getLast hrange_ne]
        simp only [Option.map_some]
        congr 1
        have hlast : (List.range (w'.length - 1)).getLast hrange_ne = w'.length - 2 := by
          rw [List.getLast_range hrange_ne]
          omega
        rw [hlast]
      constructor
      · -- d ∉ path
        intro hd_in_path
        simp only [path, List.mem_map, List.mem_range] at hd_in_path
        obtain ⟨i, hi_lt, hi_eq⟩ := hd_in_path
        have hi_ne : i ≠ w'.length - 1 := by omega
        have htail_nodup := hw'_cycle.support_nodup
        have hd_eq_getVert : d = w'.getVert (w'.length - 1) := rfl
        rw [hd_eq_getVert] at hi_eq
        have hi_pos : 0 < i ∨ i = 0 := by omega
        rcases hi_pos with hi_pos | hi_zero
        · -- i > 0: both are interior, use nodup
          have hidx_ne : i ≠ w'.length - 1 := hi_ne
          have hinj := hw'_cycle.getVert_injOn
          have hi_in : i ∈ {j | 1 ≤ j ∧ j ≤ w'.length} := by
            simp only [Set.mem_setOf_eq]
            omega
          have hlen_in : w'.length - 1 ∈ {j | 1 ≤ j ∧ j ≤ w'.length} := by
            simp only [Set.mem_setOf_eq]
            omega
          have heq : i = w'.length - 1 := hinj hi_in hlen_in hi_eq
          exact hidx_ne heq
        · -- i = 0: w'.getVert 0 = m, but d ≠ m
          subst hi_zero
          simp only [SimpleGraph.Walk.getVert_zero] at hi_eq
          exact hd_ne_m hi_eq.symm
      constructor
      · -- Consecutive vertices are adjacent
        intro i hi_succ
        simp only [path, List.getElem_map, List.getElem_range]
        have hi_lt : i < w'.length - 1 := by
          have hpath_len : path.length = w'.length - 1 := by simp [path, List.length_map, List.length_range]
          omega
        have hadj := w'.adj_getVert_succ (by omega : i < w'.length)
        exact hadj
      · -- All intermediate path vertices (at positions ≥ 1) are > m
        intro i hi_ge_1 hi_lt
        have hpath_len : path.length = w'.length - 1 := by simp [path, List.length_map, List.length_range]
        have hi_lt_path : i < w'.length - 1 := by omega
        have hi_lt_walk : i < w'.length := by omega
        have hpath_eq : path[i]'hi_lt = w'.getVert i := by
          simp only [path, List.getElem_map, List.getElem_range]
        rw [hpath_eq]
        have hv_mem_supp : w'.getVert i ∈ w'.support := SimpleGraph.Walk.getVert_mem_support w' i
        have hv_ne_m : w'.getVert i ≠ m := by
          exact cycle_getVert_interior_ne_start w' hw'_cycle i hi_ge_1 hi_lt_walk
        have hv_mem_w : w'.getVert i ∈ w.support := by
          have hsup_tail_rot := SimpleGraph.Walk.support_rotate w hm_mem
          match hsup : w'.support with
          | [] => exact absurd hsup (SimpleGraph.Walk.support_ne_nil w')
          | hd :: tl =>
            have hv_mem' : w'.getVert i ∈ hd :: tl := hsup ▸ hv_mem_supp
            cases List.mem_cons.mp hv_mem' with
            | inl h =>
              have hhd_m : hd = m := by
                have hsupp_head : w'.support.head (SimpleGraph.Walk.support_ne_nil w') = m := by
                  match w' with
                  | .nil => rfl
                  | .cons _ _ => rfl
                simp only [hsup, List.head_cons] at hsupp_head
                exact hsupp_head
              rw [h, hhd_m]
              exact hm_mem
            | inr h =>
              have htl_eq : tl = w'.support.tail := by simp [hsup]
              rw [htl_eq] at h
              have h_tail_mem : w'.getVert i ∈ w.support.tail := hsup_tail_rot.mem_iff.mp h
              exact List.mem_of_mem_tail h_tail_mem
        exact lt_of_le_of_ne (cycleMinVertex_le w hw_cycle.ne_nil (w'.getVert i) hv_mem_w) hv_ne_m.symm
  exact compact_encoding_forbids_short_cycle σ hsat hg m d c hm_lt_d hc_mem_trackVerts
    hedge_md hedge_dc_exists hpath_exists

/-! ## Helper Lemmas for CNF Evaluation -/

lemma CNF_eval_nil (σ : α → Bool) : CNF.eval σ ([] : CNF α) = true := by
  simp [CNF.eval]

lemma CNF_eval_append (σ : α → Bool) (cs1 cs2 : CNF α) :
    CNF.eval σ (cs1 ++ cs2) = (CNF.eval σ cs1 && CNF.eval σ cs2) := by
  simp [CNF.eval, List.all_append]

/-! ## PropGraph Helper Lemmas -/

/-- Edge lookup in PropGraph matches the assignment -/
lemma PropGraph_edge_eq (σ : Assignment n) (i j : Fin n) (h : i < j) :
    (PropGraph.fromAssignment σ).edge i j = σ (.edge i j h) := by
  simp only [PropGraph.fromAssignment, h, ↓reduceDIte]

/-- Adjacency in PropGraph.toSimpleGraph iff edge is true -/
lemma PropGraph_adj_iff (σ : Assignment n) (i j : Fin n) :
    (PropGraph.fromAssignment σ).toSimpleGraph.Adj i j ↔
    (PropGraph.fromAssignment σ).edge i j = true := Iff.rfl


/-! ## Triangle and Girth Lemmas -/

/-- If girth ≥ 4, no triangle exists in the graph from an assignment -/
lemma no_triangle_edges {n : Nat} (σ : Assignment n)
    (hgirth : Constraint.GirthAtLeast (PropGraph.fromAssignment σ).toSimpleGraph 4)
    (i j k : Fin n) (hi_ne_j : i ≠ j) (hj_ne_k : j ≠ k) (hi_ne_k : i ≠ k)
    (hij : (PropGraph.fromAssignment σ).toSimpleGraph.Adj i j)
    (hjk : (PropGraph.fromAssignment σ).toSimpleGraph.Adj j k)
    (hik : (PropGraph.fromAssignment σ).toSimpleGraph.Adj i k) : False := by
  let G := (PropGraph.fromAssignment σ).toSimpleGraph
  let w : G.Walk i i := SimpleGraph.Walk.cons hij
    (SimpleGraph.Walk.cons hjk
      (SimpleGraph.Walk.cons (G.symm hik) SimpleGraph.Walk.nil))
  have hw_cycle : w.IsCycle := by
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    constructor
    · rw [SimpleGraph.Walk.cons_isPath_iff]
      constructor
      · rw [SimpleGraph.Walk.cons_isPath_iff]
        constructor
        · exact SimpleGraph.Walk.IsPath.nil
        · simp only [SimpleGraph.Walk.support_nil, List.mem_singleton]
          exact hi_ne_k.symm
      · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons]
        push_neg
        refine ⟨hj_ne_k, hi_ne_j.symm, ?_⟩; simp
    · simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
                 List.mem_cons, List.mem_nil_iff, or_false]
      push_neg
      constructor
      · intro h; rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hi_ne_j h1; exact hi_ne_k h1]
      · intro h; rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact hi_ne_k h1; exact hj_ne_k h2]
  have hw_len : w.length = 3 := rfl
  have hgirth_w := hgirth i w hw_cycle
  rw [hw_len] at hgirth_w
  exact Nat.not_succ_le_self 3 hgirth_w

/-- A triangle in a graph contradicts girth ≥ 4 -/
lemma no_triangle_of_girth_ge_4 {n : Nat} (G : SimpleGraph (Fin n))
    (hgirth : Constraint.GirthAtLeast G 4)
    (i j k : Fin n) (hi_ne_j : i ≠ j) (hj_ne_k : j ≠ k) (hi_ne_k : i ≠ k)
    (hij : G.Adj i j) (hjk : G.Adj j k) (hik : G.Adj i k) : False := by
  let w : G.Walk i i := SimpleGraph.Walk.cons hij
    (SimpleGraph.Walk.cons hjk
      (SimpleGraph.Walk.cons (G.symm hik) SimpleGraph.Walk.nil))
  have hw_cycle : w.IsCycle := by
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    constructor
    · -- The tail is a path: j → k → i
      rw [SimpleGraph.Walk.cons_isPath_iff]
      constructor
      · rw [SimpleGraph.Walk.cons_isPath_iff]
        constructor
        · exact SimpleGraph.Walk.IsPath.nil
        · simp only [SimpleGraph.Walk.support_nil, List.mem_singleton]
          exact hi_ne_k.symm
      · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                   List.mem_cons]
        push_neg
        refine ⟨hj_ne_k, hi_ne_j.symm, ?_⟩
        simp
    · -- s(i, j) ∉ edges of (j → k → i)
      simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
                 List.mem_cons, List.mem_nil_iff, or_false]
      push_neg
      constructor
      · -- s(i, j) ≠ s(j, k)
        intro h
        rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hi_ne_j h1
        · exact hi_ne_k h1
      · -- s(i, j) ≠ s(k, i)
        intro h
        rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hi_ne_k h1
        · exact hj_ne_k h2
  have hw_len : w.length = 3 := rfl
  have hgirth_w := hgirth i w hw_cycle
  omega

/-! ## Witness Assignment Construction -/

/-- Semantic reachability: can vertex k be reached from i within d hops (not using edges to j)?
    This is the semantic value that aux variables should have for the encoding to be satisfiable. -/
def semanticReachable (σ : Assignment n) (i j k : Fin n) (d : Nat) : Bool :=
  match d with
  | 0 => -- Can reach k directly from i (if edge exists)
    if hik : i < k then σ (.edge i k hik)
    else if hki : k < i then σ (.edge k i hki)
    else false
  | d + 1 => -- Can reach k via d+1 hops
    semanticReachable σ i j k d ||
    (List.finRange n).any fun l =>
      l ≠ j && -- Don't use edges to j
      (if hkl : k < l then σ (.edge k l hkl)
       else if hlk : l < k then σ (.edge l k hlk)
       else false) &&
      semanticReachable σ i j l d

/-- Witness assignment: agrees with σ_edge on edge vars, sets aux vars to semantic reachability.
    This is a simplified version that just uses false for aux vars - the actual completeness
    proof for g > 4 requires more careful handling of aux vars. -/
def witnessAssignment (σ_edge : Assignment n) : Assignment n := fun v =>
  match v with
  | .edge i j h => σ_edge (.edge i j h)
  | .aux _ => false

lemma witnessAssignment_Assignment.agreeOnEdges (σ_edge : Assignment n) :
    Assignment.agreeOnEdges (witnessAssignment σ_edge) σ_edge := by
  intro i j h
  simp only [witnessAssignment]

lemma witnessAssignment_aux_false (σ_edge : Assignment n) (idx : Nat) :
    witnessAssignment σ_edge (.aux idx) = false := by
  simp only [witnessAssignment]

lemma witnessAssignment_edge (σ_edge : Assignment n) (i j : Fin n) (h : i < j) :
    witnessAssignment σ_edge (.edge i j h) = σ_edge (.edge i j h) := by
  simp only [witnessAssignment]

/-! ## Semantic Reachability Properties -/

/-- Semantic reachability is monotonic in depth -/
lemma semanticReachable_mono (σ : Assignment n) (i j k : Fin n) (d : Nat) :
    semanticReachable σ i j k d = true → semanticReachable σ i j k (d + 1) = true := by
  intro h
  simp only [semanticReachable, h, Bool.true_or]

/-- If there's a path from i to k (avoiding j) of length ≤ d, and edge(k, l) with k ≠ j, then
    l is reachable from i (avoiding j) in d+1 steps -/
lemma semanticReachable_extend (σ : Assignment n) (i j k l : Fin n) (d : Nat)
    (hkl : (PropGraph.fromAssignment σ).toSimpleGraph.Adj k l)
    (hk_reach : semanticReachable σ i j k d = true)
    (hk_ne_j : k ≠ j) :
    semanticReachable σ i j l (d + 1) = true := by
  simp only [semanticReachable, Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and,
             Bool.and_eq_true, ne_eq, decide_eq_true_eq]
  right
  use k
  constructor
  · constructor
    · exact hk_ne_j
    · -- Need edge condition: edge(l, k) = true
      rw [PropGraph_adj_iff, PropGraph.fromAssignment] at hkl
      by_cases hlk : l < k
      · simp only [hlk, ↓reduceDIte]
        simp only [hlk, ↓reduceDIte, not_lt_of_gt hlk] at hkl
        exact hkl
      · have hkl' : k < l := by
          cases Nat.lt_trichotomy l.val k.val with
          | inl h => exact absurd h hlk
          | inr h => cases h with
            | inl h =>
              exfalso
              have hkeq : k = l := Fin.ext h.symm
              have : (PropGraph.fromAssignment σ).edge k l = true := hkl
              rw [hkeq] at this
              have hirrefl := (PropGraph.fromAssignment σ).irrefl l
              rw [hirrefl] at this
              exact Bool.false_ne_true this
            | inr h => exact h
        simp only [hlk, hkl', ↓reduceDIte]
        simp only [hkl', ↓reduceDIte] at hkl
        exact hkl
  · exact hk_reach

/-- Helper: convert edge condition from semanticReachable to PropGraph adjacency -/
lemma edge_cond_to_adj {n : Nat} (σ : Assignment n) (k l : Fin n)
    (h : (if hkl : k < l then σ (.edge k l hkl)
          else if hlk : l < k then σ (.edge l k hlk)
          else false) = true) :
    (PropGraph.fromAssignment σ).toSimpleGraph.Adj l k := by
  rw [PropGraph_adj_iff, PropGraph.fromAssignment]
  by_cases hlk : l < k
  · simp only [hlk, ↓reduceDIte]
    have hkl : ¬(k < l) := Nat.lt_asymm hlk
    simp only [hkl, hlk, ↓reduceDIte] at h
    exact h
  · by_cases hkl : k < l
    · simp only [hlk, hkl, ↓reduceDIte]
      simp only [hkl, ↓reduceDIte] at h
      exact h
    · exfalso
      simp only [hkl, hlk, ↓reduceDIte] at h
      exact Bool.false_ne_true h

/-- semanticReachable implies the existence of a walk from i to k -/
lemma semanticReachable_walk {n : Nat} (σ : Assignment n) (i j k : Fin n) (d : Nat)
    (hreach : semanticReachable σ i j k d = true)
    (hk_ne_i : k ≠ i) :
    ∃ (w : (PropGraph.fromAssignment σ).toSimpleGraph.Walk i k), w.length ≤ d + 1 := by
  induction d generalizing k with
  | zero =>
    simp only [semanticReachable] at hreach
    have hadj : (PropGraph.fromAssignment σ).toSimpleGraph.Adj i k := by
      rw [PropGraph_adj_iff, PropGraph.fromAssignment]
      by_cases hik : i < k
      · simp only [hik, ↓reduceDIte] at hreach ⊢; exact hreach
      · by_cases hki : k < i
        · simp only [hik, hki, ↓reduceDIte] at hreach ⊢; exact hreach
        · simp only [hik, hki, ↓reduceDIte] at hreach
          exact Bool.false_ne_true hreach |>.elim
    use SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil
    simp
  | succ d ih =>
    simp only [semanticReachable, Bool.or_eq_true] at hreach
    rcases hreach with hprev | hext
    · obtain ⟨w, hw⟩ := ih k hprev hk_ne_i
      exact ⟨w, Nat.le_trans hw (Nat.le_succ _)⟩
    · rw [List.any_eq_true] at hext
      obtain ⟨l, _, hprop⟩ := hext
      simp only [Bool.and_eq_true, ne_eq, decide_eq_true_eq] at hprop
      obtain ⟨⟨_, hedge⟩, hreach_l⟩ := hprop
      have hadj_lk : (PropGraph.fromAssignment σ).toSimpleGraph.Adj l k :=
        edge_cond_to_adj σ k l hedge
      by_cases hl_eq_i : l = i
      · subst hl_eq_i
        use SimpleGraph.Walk.cons hadj_lk SimpleGraph.Walk.nil
        simp
      · obtain ⟨w_il, hw_il⟩ := ih l hreach_l hl_eq_i
        use w_il.append (SimpleGraph.Walk.cons hadj_lk SimpleGraph.Walk.nil)
        simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
                   SimpleGraph.Walk.length_nil]
        omega




/-! ## CNF Evaluation Helper Lemmas -/

lemma CNF_eval_all {α : Type*} (σ : α → Bool) (cs : CNF α) :
    CNF.eval σ cs = true ↔ ∀ c ∈ cs, Clause.eval σ c = true := by
  simp only [CNF.eval, List.all_eq_true]

lemma Clause_eval_any {α : Type*} (σ : α → Bool) (c : Clause α) :
    Clause.eval σ c = true ↔ ∃ l ∈ c, Literal.eval σ l = true := by
  simp only [Clause.eval, List.any_eq_true]

lemma Literal_eval_neg {α : Type*} (σ : α → Bool) (v : α) :
    Literal.eval σ (Literal.neg v) = true ↔ σ v = false := by
  simp only [Literal.eval, Literal.neg]
  cases σ v <;> decide

lemma Literal_eval_pos {α : Type*} (σ : α → Bool) (v : α) :
    Literal.eval σ (Literal.pos v) = true ↔ σ v = true := by
  simp only [Literal.eval, Literal.pos]
  cases σ v <;> decide

/-! ## Girth Monotonicity -/

/-- If girth is at least g, it's also at least any smaller value -/
lemma GirthAtLeast_mono {n : Nat} (G : SimpleGraph (Fin n)) {g₁ g₂ : Nat}
    (h : g₁ ≤ g₂) (hgirth : Constraint.GirthAtLeast G g₂) : Constraint.GirthAtLeast G g₁ := by
  intro v w hw
  exact Nat.le_trans h (hgirth v w hw)

/-! ## Edge Variable Correspondence -/

/-- The PropGraph edge lookup is symmetric in assignment -/
lemma PropGraph_edge_symm (σ : Assignment n) (i j : Fin n) :
    (PropGraph.fromAssignment σ).edge i j = (PropGraph.fromAssignment σ).edge j i := by
  exact (PropGraph.fromAssignment σ).symm i j

/-- Edge variable for i < j corresponds to PropGraph edge -/
lemma edge_var_eq_PropGraph (σ : Assignment n) (i j : Fin n) (h : i < j) :
    σ (.edge i j h) = (PropGraph.fromAssignment σ).edge i j := by
  simp only [PropGraph.fromAssignment, h, ↓reduceDIte]

/-! ## Encoding Completeness Helper -/

/-- Membership in list built by foldl with append -/
lemma mem_foldl_append {α β : Type*} (f : α → List β) (l : List α) (init : List β) (x : β) :
    x ∈ l.foldl (fun acc a => acc ++ f a) init ↔ x ∈ init ∨ ∃ a ∈ l, x ∈ f a := by
  induction l generalizing init with
  | nil => simp
  | cons h t ih =>
    simp only [List.foldl_cons]
    rw [ih]
    simp only [List.mem_append, List.mem_cons]
    constructor
    · intro h'
      rcases h' with (hx | hx) | ⟨a, ha, hxa⟩
      · left; exact hx
      · right; exact ⟨h, Or.inl rfl, hx⟩
      · right; exact ⟨a, Or.inr ha, hxa⟩
    · intro h'
      rcases h' with hx | ⟨a, ha, hxa⟩
      · left; left; exact hx
      · rcases ha with rfl | ha
        · left; right; exact hxa
        · right; exact ⟨a, ha, hxa⟩

/-- Helper: if a negative literal evaluates to false, the variable is true -/
lemma neg_literal_false_iff {n : Nat} (σ : Assignment n) (v : PropVar n) :
    Literal.eval σ (Literal.neg v) = false ↔ σ v = true := by
  simp only [Literal.eval, Literal.neg]
  cases σ v <;> decide

/-- Helper: edge adjacency from literal evaluation -/
lemma edge_adj_of_neg_false {n : Nat} (σ : Assignment n) (i j : Fin n) (h : i < j)
    (heval : Literal.eval (witnessAssignment σ) (Literal.neg (.edge i j h)) = false) :
    (PropGraph.fromAssignment σ).toSimpleGraph.Adj i j := by
  rw [neg_literal_false_iff] at heval
  simp only [witnessAssignment] at heval
  rw [PropGraph_adj_iff_edge]
  simp only [h, ↓reduceDIte]
  exact heval

/-- Helper: Membership in foldl-built CNF for g=4 encoding.
    A clause is in the result iff it comes from some pair's filterMap. -/
private lemma g4_foldl_mem {n : Nat}
    (pairs : List (Fin n × Fin n)) (init : CNF (PropVar n) × Nat)
    (clause : Clause (PropVar n))
    (hclause : clause ∈ (pairs.foldl
      (fun (acc : CNF (PropVar n) × Nat) (p : Fin n × Fin n) =>
        let trackVerts := reachabilityVertices n p.1 p.2
        if trackVerts.isEmpty then acc
        else (acc.1 ++ (encodeMinGirthCompactAux.encodePairGirth n 4 p.1 p.2 trackVerts (0 + acc.2)).1,
              acc.2 + (encodeMinGirthCompactAux.encodePairGirth n 4 p.1 p.2 trackVerts (0 + acc.2)).2))
      init).1) :
    clause ∈ init.1 ∨ ∃ p ∈ pairs, clause ∈ (encodeMinGirthCompactAux.encodePairGirth n 4 p.1 p.2
        (reachabilityVertices n p.1 p.2) 0).1 := by
  induction pairs generalizing init with
  | nil => left; exact hclause
  | cons p ps ih =>
    simp only [List.foldl_cons] at hclause
    by_cases hempty : (reachabilityVertices n p.1 p.2).isEmpty
    · simp only [hempty, ↓reduceIte] at hclause
      rcases ih init hclause with h | ⟨q, hq_mem, hq_clause⟩
      · left; exact h
      · right; exact ⟨q, List.mem_cons_of_mem _ hq_mem, hq_clause⟩
    · simp only [hempty] at hclause
      let newInit := (init.1 ++ (encodeMinGirthCompactAux.encodePairGirth n 4 p.1 p.2
          (reachabilityVertices n p.1 p.2) (0 + init.2)).1,
          init.2 + (encodeMinGirthCompactAux.encodePairGirth n 4 p.1 p.2
          (reachabilityVertices n p.1 p.2) (0 + init.2)).2)
      rcases ih newInit hclause with h | ⟨q, hq_mem, hq_clause⟩
      · rw [List.mem_append] at h
        rcases h with h_init | h_pair
        · left; exact h_init
        · right
          refine ⟨p, ?_, ?_⟩
          · exact List.Mem.head ps
          · simp only [encodeMinGirthCompactAux.encodePairGirth, Nat.sub_self, ↓reduceIte] at h_pair ⊢
            exact h_pair
      · right; exact ⟨q, List.mem_cons_of_mem p hq_mem, hq_clause⟩

/-- Clause membership in g=4 encoding: for any clause in the encoding,
    it comes from some pair (i,j) with i < j and vertex k in reachabilityVertices.
    This is a technical lemma about the encoding structure. -/
private lemma g4_clause_mem_characterization {n : Nat} (clause : Clause (PropVar n))
    (hclause : clause ∈ encodeMinGirthCompact n 4) :
    ∃ (i j : Fin n) (hij : i < j) (k : Fin n),
      k ∈ reachabilityVertices n i j ∧
      clause = [Literal.neg (.edge i j hij),
                Literal.neg (if hjk : j < k then .edge j k hjk
                             else if hkj : k < j then .edge k j hkj else .aux 0),
                Literal.neg (if hik : i < k then .edge i k hik
                             else if hki : k < i then .edge k i hki else .aux 0)] := by
  simp only [encodeMinGirthCompact, encodeMinGirthCompactAux,
             show ¬(4 ≤ 3) from by decide, ↓reduceIte] at hclause
  have hmem := g4_foldl_mem _ ([], 0) clause hclause
  simp only [List.not_mem_nil, false_or] at hmem
  obtain ⟨⟨i, j⟩, hp_mem, hclause_in⟩ := hmem
  simp only [encodeMinGirthCompactAux.encodePairGirth, Nat.sub_self, ↓reduceIte] at hclause_in
  simp only [List.mem_filterMap] at hclause_in
  obtain ⟨k, hk_mem, hclause_eq⟩ := hclause_in
  have hij : i < j := by
    simp only [List.mem_flatten, List.mem_map] at hp_mem
    obtain ⟨row, ⟨i', hi'_mem, hrow_eq⟩, hij_mem⟩ := hp_mem
    subst hrow_eq
    simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and,
               decide_eq_true_eq, Prod.mk.injEq] at hij_mem
    obtain ⟨j', ⟨hj'_lt, hi_eq, hj_eq⟩⟩ := hij_mem
    subst hi_eq hj_eq
    exact hj'_lt
  simp only [hij, ↓reduceDIte, Option.some.injEq] at hclause_eq
  exact ⟨i, j, hij, k, hk_mem, hclause_eq.symm⟩

/-- For g=4, the witnessAssignment satisfies all clauses.
    The encoding only contains triangle-blocking clauses. If girth ≥ 4, no triangles exist,
    so at least one edge in each potential triangle is absent, making at least one literal true. -/
private lemma g4_witnessAssignment_sat {n : Nat} (σ_edge : Assignment n)
    (hgirth : Constraint.GirthAtLeast (PropGraph.fromAssignment σ_edge).toSimpleGraph 4) :
    CNF.eval (witnessAssignment σ_edge) (encodeMinGirthCompact n 4) = true := by
  rw [CNF_eval_all]
  intro clause hclause
  rw [Clause_eval_any]
  by_contra hcontra
  push_neg at hcontra
  simp only [Bool.not_eq_true] at hcontra
  obtain ⟨i, j, hij, k, hk_mem, hclause_eq⟩ := g4_clause_mem_characterization clause hclause
  simp only [reachabilityVertices, List.mem_filter, List.mem_finRange, true_and,
             Bool.and_eq_true, decide_eq_true_eq] at hk_mem
  have hk_gt_i : i < k := hk_mem.1.1
  have hk_ne_j : k ≠ j := hk_mem.2
  subst hclause_eq
  set lit1 : Literal (PropVar n) := Literal.neg (PropVar.edge i j hij) with hlit1_def
  set lit2 : Literal (PropVar n) := Literal.neg (if hjk : j < k then PropVar.edge j k hjk
                           else if hkj : k < j then PropVar.edge k j hkj else PropVar.aux 0) with hlit2_def
  set lit3 : Literal (PropVar n) := Literal.neg (if hik : i < k then PropVar.edge i k hik
                           else if hki : k < i then PropVar.edge k i hki else PropVar.aux 0) with hlit3_def
  have hmem1 : lit1 ∈ [lit1, lit2, lit3] := List.Mem.head _
  have hmem2 : lit2 ∈ [lit1, lit2, lit3] := List.Mem.tail _ (List.Mem.head _)
  have hmem3 : lit3 ∈ [lit1, lit2, lit3] := List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  have h1 := hcontra lit1 hmem1
  have h2 := hcontra lit2 hmem2
  have h3 := hcontra lit3 hmem3
  simp only [hlit1_def, hlit2_def, hlit3_def] at h1 h2 h3
  rw [neg_literal_false_iff] at h1 h2 h3
  simp only [witnessAssignment] at h1 h2 h3
  have adj_ij : (PropGraph.fromAssignment σ_edge).toSimpleGraph.Adj i j := by
    rw [PropGraph_adj_iff_edge]
    simp only [hij, ↓reduceDIte]
    exact h1
  have adj_ik : (PropGraph.fromAssignment σ_edge).toSimpleGraph.Adj i k := by
    rw [PropGraph_adj_iff_edge]
    simp only [hk_gt_i, ↓reduceDIte] at h3 ⊢
    exact h3
  have adj_jk : (PropGraph.fromAssignment σ_edge).toSimpleGraph.Adj j k := by
    rw [PropGraph_adj_iff]
    by_cases hjk : j < k
    · simp only [PropGraph.fromAssignment, hjk, ↓reduceDIte]
      simp only [hjk, ↓reduceDIte] at h2
      exact h2
    · have hkj : k < j := Nat.lt_of_le_of_ne (Nat.not_lt.mp hjk) (fun h => hk_ne_j (Fin.ext h))
      simp only [PropGraph.fromAssignment, hjk, hkj, ↓reduceDIte]
      simp only [hjk, ↓reduceDIte, hkj] at h2
      exact h2
  have hi_ne_j : i ≠ j := fun h => Nat.lt_irrefl _ (h ▸ hij)
  have hj_ne_k : j ≠ k := fun h => hk_ne_j h.symm
  have hi_ne_k : i ≠ k := fun h => Nat.lt_irrefl _ (h ▸ hk_gt_i)
  exact no_triangle_edges σ_edge hgirth i j k hi_ne_j hj_ne_k hi_ne_k adj_ij adj_jk adj_ik

/-! ## Semantic Witness for g > 4 -/

/-- Compute the aux variable start index for a given pair (m, d).
    This is the cumulative count of aux vars used by all pairs before (m, d). -/
def auxStartForPair (n g : Nat) (m d : Fin n) : Nat :=
  let pairs := List.flatten <| (List.finRange n).map fun i =>
    ((List.finRange n).filter (i < ·)).map fun j => (i, j)
  let pairsBefore := pairs.takeWhile (· ≠ (m, d))
  pairsBefore.foldl (fun acc (i, j) =>
    let trackVerts := reachabilityVertices n i j
    if trackVerts.isEmpty then acc
    else acc + (g - 4) * trackVerts.length) 0

/-- Semantic witness for g > 4: sets aux vars according to reachability.
    For an aux var at index idx, we determine which (pair, iter, vertex) it represents
    and set it to true iff the vertex is reachable in that many steps. -/
noncomputable def semanticWitness (n g : Nat) (σ_edge : Assignment n) : Assignment n := fun v =>
  match v with
  | .edge i j h => σ_edge (.edge i j h)
  | .aux idx =>
    let pairs := List.flatten <| (List.finRange n).map fun i =>
      ((List.finRange n).filter (i < ·)).map fun j => (i, j)
    let numIterations := g - 4
    let findPair : Option ((Fin n × Fin n) × Nat × Nat) := pairs.foldl
      (fun (acc : Option ((Fin n × Fin n) × Nat × Nat) × Nat)
           (p : Fin n × Fin n) =>
        match acc.1 with
        | some _ => acc  -- Already found
        | none =>
          let trackVerts := reachabilityVertices n p.1 p.2
          if trackVerts.isEmpty then acc
          else
            let auxPerIteration := trackVerts.length
            let totalAux := numIterations * auxPerIteration
            let auxStart := acc.2
            if auxStart ≤ idx ∧ idx < auxStart + totalAux then
              let localIdx := idx - auxStart
              let iter := localIdx / auxPerIteration + 1
              let kIdx := localIdx % auxPerIteration
              (some (p, iter, kIdx), auxStart + totalAux)
            else
              (none, auxStart + totalAux))
      (none, 0)
    |>.1
    match findPair with
    | some ((m, d), iter, kIdx) =>
      let trackVerts := reachabilityVertices n m d
      match trackVerts[kIdx]? with
      | some k => semanticReachable σ_edge m d k iter
      | none => false
    | none => false

lemma semanticWitness_Assignment.agreeOnEdges (n g : Nat) (σ_edge : Assignment n) :
    Assignment.agreeOnEdges (semanticWitness n g σ_edge) σ_edge := by
  intro i j h
  simp only [semanticWitness]

/-! ## Clause Satisfaction for g > 4 -/

/-
  Helper lemma: The pairs list contains (m, d) when m < d.
  This is needed to show that the fold in semanticWitness will process (m, d).
-/
private lemma pairs_mem_of_lt {n : Nat} (m d : Fin n) (hmd : m < d) :
    (m, d) ∈ (List.flatten <| (List.finRange n).map fun i =>
      ((List.finRange n).filter (i < ·)).map fun j => (i, j)) := by
  rw [List.mem_flatten]
  use ((List.finRange n).filter (m < ·)).map fun j => (m, j)
  constructor
  · rw [List.mem_map]
    use m
    constructor
    · exact List.mem_finRange m
    · rfl
  · rw [List.mem_map]
    use d
    constructor
    · rw [List.mem_filter]
      exact ⟨List.mem_finRange d, decide_eq_true hmd⟩
    · rfl

/-- The pairs list used in the encoding -/
private def pairsList (n : Nat) : List (Fin n × Fin n) :=
  List.flatten <| (List.finRange n).map fun i =>
    ((List.finRange n).filter (i < ·)).map fun j => (i, j)

/-- The findPair fold function type -/
private def FindPairState (n : Nat) : Type :=
  Option ((Fin n × Fin n) × Nat × Nat) × Nat

/-- The findPair fold step function -/
private def findPairStep (n g : Nat) (idx : Nat) (acc : FindPairState n) (p : Fin n × Fin n) :
    FindPairState n :=
  match acc.1 with
  | some _ => acc  -- Already found
  | none =>
    let trackVerts := reachabilityVertices n p.1 p.2
    if trackVerts.isEmpty then acc
    else
      let numIterations := g - 4
      let auxPerIteration := trackVerts.length
      let totalAux := numIterations * auxPerIteration
      let auxStart := acc.2
      if auxStart ≤ idx ∧ idx < auxStart + totalAux then
        let localIdx := idx - auxStart
        let iter := localIdx / auxPerIteration + 1
        let kIdx := localIdx % auxPerIteration
        (some (p, iter, kIdx), auxStart + totalAux)
      else
        (none, auxStart + totalAux)

/-- The fold used in semanticWitness is equivalent to findPairStep -/
private lemma semanticWitness_fold_eq (n g idx : Nat) (pairs : List (Fin n × Fin n)) :
    pairs.foldl (findPairStep n g idx) (none, 0) =
    pairs.foldl
      (fun (acc : Option ((Fin n × Fin n) × Nat × Nat) × Nat) (p : Fin n × Fin n) =>
        match acc.1 with
        | some _ => acc
        | none =>
          let trackVerts := reachabilityVertices n p.1 p.2
          if trackVerts.isEmpty then acc
          else
            let auxPerIteration := trackVerts.length
            let totalAux := (g - 4) * auxPerIteration
            let auxStart := acc.2
            if auxStart ≤ idx ∧ idx < auxStart + totalAux then
              let localIdx := idx - auxStart
              let iter := localIdx / auxPerIteration + 1
              let kIdx := localIdx % auxPerIteration
              (some (p, iter, kIdx), auxStart + totalAux)
            else
              (none, auxStart + totalAux))
      (none, 0) := by
  rfl

/-- Helper: once we found a pair, the fold keeps .2 unchanged -/
private lemma findPairFold_found_snd {n g idx : Nat} (pairs : List (Fin n × Fin n))
    (val : (Fin n × Fin n) × Nat × Nat) (init : Nat) :
    (pairs.foldl (findPairStep n g idx) (some val, init)).2 = init := by
  induction pairs generalizing init with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons, findPairStep]
    exact ih init

/-- Helper: once we found a pair, the fold keeps .1 unchanged -/
private lemma findPairFold_found_fst {n g idx : Nat} (pairs : List (Fin n × Fin n))
    (val : (Fin n × Fin n) × Nat × Nat) (init : Nat) :
    (pairs.foldl (findPairStep n g idx) (some val, init)).1 = some val := by
  induction pairs generalizing init with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons, findPairStep]
    exact ih init

/-- If x ∈ l, then dropWhile (· ≠ x) starts with x -/
private lemma dropWhile_ne_starts_with {α : Type*} [DecidableEq α] (l : List α) (x : α) (hx : x ∈ l) :
    ∃ tl, l.dropWhile (· ≠ x) = x :: tl := by
  induction l with
  | nil => simp at hx
  | cons a as ih =>
    simp only [List.dropWhile_cons]
    split_ifs with h
    · simp only [ne_eq, decide_eq_true_eq] at h
      cases List.mem_cons.mp hx with
      | inl heq => exact absurd heq.symm h
      | inr hmem => exact ih hmem
    · simp only [ne_eq, decide_eq_true_eq, not_not] at h
      use as
      rw [h]

/-- Helper: the aux count fold is additive in its initial value -/
private lemma auxCountFold_add {n g : Nat} (a b : Nat) (pairs : List (Fin n × Fin n)) :
    pairs.foldl (fun acc (p : Fin n × Fin n) =>
      let trackVerts := reachabilityVertices n p.1 p.2
      if trackVerts.isEmpty then acc
      else acc + (g - 4) * trackVerts.length) (a + b) =
    a + pairs.foldl (fun acc (p : Fin n × Fin n) =>
      let trackVerts := reachabilityVertices n p.1 p.2
      if trackVerts.isEmpty then acc
      else acc + (g - 4) * trackVerts.length) b := by
  induction pairs generalizing b with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons]
    split_ifs with h
    · exact ih b
    · have : a + b + (g - 4) * (reachabilityVertices n p.1 p.2).length =
             a + (b + (g - 4) * (reachabilityVertices n p.1 p.2).length) := by omega
      rw [this]
      exact ih (b + (g - 4) * (reachabilityVertices n p.1 p.2).length)


/-- Helper: when we process pairs before target, fold returns none and accumulates correctly -/
private lemma findPairFold_before_target {n g idx : Nat} (pairs : List (Fin n × Fin n))
    (target : Fin n × Fin n) (init : Nat)
    (hidx_ge : idx ≥ init + pairs.foldl (fun acc (p : Fin n × Fin n) =>
      let trackVerts := reachabilityVertices n p.1 p.2
      if trackVerts.isEmpty then acc else acc + (g - 4) * trackVerts.length) 0)
    (hall : ∀ p ∈ pairs, p ≠ target) :
    (pairs.foldl (findPairStep n g idx) (none, init)).1 = none ∧
    (pairs.foldl (findPairStep n g idx) (none, init)).2 =
      init + pairs.foldl (fun acc (p : Fin n × Fin n) =>
        let trackVerts := reachabilityVertices n p.1 p.2
        if trackVerts.isEmpty then acc else acc + (g - 4) * trackVerts.length) 0 := by
  induction pairs generalizing init with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, findPairStep]
    have hp_ne : p ≠ target := hall p (by simp)
    have hps_ne : ∀ q ∈ ps, q ≠ target := fun q hq => hall q (List.mem_cons_of_mem p hq)
    simp only [List.foldl_cons] at hidx_ge
    split_ifs at hidx_ge with h_emp_idx
    · -- trackVerts empty in hidx_ge
      split_ifs
      · -- trackVerts is empty in goal too
        exact ih init hidx_ge hps_ne
    · -- trackVerts not empty in hidx_ge
      rw [auxCountFold_add] at hidx_ge
      split_ifs with hemp
      · -- idx in range for this pair, but hidx_ge says idx is beyond all pairs before target
        have h1 : idx < init + (g - 4) * (reachabilityVertices n p.1 p.2).length := hemp.2
        have hfold_eq := auxCountFold_add (g := g) ((g - 4) * (reachabilityVertices n p.1 p.2).length) 0 ps
        simp only [Nat.add_zero] at hfold_eq
        rw [hfold_eq] at hidx_ge
        have hfold_nonneg : 0 ≤ ps.foldl (fun acc q =>
          let tv := reachabilityVertices n q.1 q.2
          if tv.isEmpty then acc else acc + (g - 4) * tv.length) 0 := Nat.zero_le _
        omega
      · -- idx not in range for this pair, continue to next pair
        simp only [Nat.zero_add] at hidx_ge ⊢
        have hfold_eq := auxCountFold_add (g := g) ((g - 4) * (reachabilityVertices n p.1 p.2).length) 0 ps
        simp only [Nat.add_zero] at hfold_eq
        rw [hfold_eq] at hidx_ge
        have hfolds_eq : ps.foldl (fun acc q =>
              let tv := reachabilityVertices n q.1 q.2
              if tv.isEmpty then acc else acc + (g - 4) * tv.length) 0 =
            ps.foldl (fun acc p =>
              if (reachabilityVertices n p.1 p.2).isEmpty then acc
              else acc + (g - 4) * (reachabilityVertices n p.1 p.2).length) 0 := rfl
        have hidx_ge' : idx ≥ (init + (g - 4) * (reachabilityVertices n p.1 p.2).length) +
            ps.foldl (fun acc q =>
              let tv := reachabilityVertices n q.1 q.2
              if tv.isEmpty then acc else acc + (g - 4) * tv.length) 0 := by
          rw [hfolds_eq]; omega
        have hih := ih (init + (g - 4) * (reachabilityVertices n p.1 p.2).length) hidx_ge' hps_ne
        refine ⟨hih.1, ?_⟩
        rw [hih.2, hfold_eq]
        ring


/-- Index decoding: if localIdx = (iter - 1) * auxPerIter + kIdx where kIdx < auxPerIter,
    then localIdx / auxPerIter = iter - 1 and localIdx % auxPerIter = kIdx -/
private lemma index_decode_div {iter kIdx auxPerIter : Nat}
    (hkIdx : kIdx < auxPerIter) :
    ((iter - 1) * auxPerIter + kIdx) / auxPerIter = iter - 1 := by
  have hpos : 0 < auxPerIter := Nat.lt_of_le_of_lt (Nat.zero_le _) hkIdx
  rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hkIdx, Nat.add_zero]

private lemma index_decode_mod {iter kIdx auxPerIter : Nat}
    (hkIdx : kIdx < auxPerIter) :
    ((iter - 1) * auxPerIter + kIdx) % auxPerIter = kIdx := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hkIdx]

/-- Combining the index decoding lemmas -/
private lemma index_decode_iter {iter kIdx auxPerIter : Nat}
    (hkIdx : kIdx < auxPerIter) (hiter : 0 < iter) :
    ((iter - 1) * auxPerIter + kIdx) / auxPerIter + 1 = iter := by
  rw [index_decode_div hkIdx]
  omega

private lemma findPairFold_finds_pair (n g : Nat) (m d : Fin n) (hmd : m < d)
    (kIdx iter : Nat)
    (hkIdx : kIdx < (reachabilityVertices n m d).length)
    (hiter : 0 < iter) (hiter_bound : iter ≤ g - 4)
    (_hg : g > 4) :
    let pairs := pairsList n
    let trackVerts := reachabilityVertices n m d
    let auxPerIter := trackVerts.length
    let auxStart := auxStartForPair n g m d
    let idx := auxStart + (iter - 1) * auxPerIter + kIdx
    (pairs.foldl (findPairStep n g idx) (none, 0)).1 = some ((m, d), iter, kIdx) := by
  intro pairs trackVerts auxPerIter auxStart idx
  have hmem : (m, d) ∈ pairs := pairs_mem_of_lt m d hmd
  have hne : trackVerts.length > 0 := Nat.lt_of_le_of_lt (Nat.zero_le _) hkIdx
  have hne_empty : ¬trackVerts.isEmpty := by
    simp only [List.isEmpty_iff]
    exact List.length_pos_iff.mp hne
  have hsplit : pairs.takeWhile (· ≠ (m, d)) ++ pairs.dropWhile (· ≠ (m, d)) = pairs :=
    List.takeWhile_append_dropWhile
  obtain ⟨tl, hdrop⟩ := dropWhile_ne_starts_with pairs (m, d) hmem
  conv_lhs => rw [← hsplit, List.foldl_append]
  have haux_eq : auxStart = (pairs.takeWhile (· ≠ (m, d))).foldl
      (fun acc (q : Fin n × Fin n) =>
        if (reachabilityVertices n q.1 q.2).isEmpty then acc
        else acc + (g - 4) * (reachabilityVertices n q.1 q.2).length) 0 := rfl
  have hidx_ge : idx ≥ 0 + (pairs.takeWhile (· ≠ (m, d))).foldl
      (fun acc (q : Fin n × Fin n) =>
        let tv := reachabilityVertices n q.1 q.2
        if tv.isEmpty then acc else acc + (g - 4) * tv.length) 0 := by
    simp only [Nat.zero_add]
    have hfolds_eq : (pairs.takeWhile (· ≠ (m, d))).foldl
        (fun acc q => let tv := reachabilityVertices n q.1 q.2
          if tv.isEmpty then acc else acc + (g - 4) * tv.length) 0 =
        (pairs.takeWhile (· ≠ (m, d))).foldl
        (fun acc (q : Fin n × Fin n) =>
          if (reachabilityVertices n q.1 q.2).isEmpty then acc
          else acc + (g - 4) * (reachabilityVertices n q.1 q.2).length) 0 := rfl
    rw [hfolds_eq, ← haux_eq]
    omega
  have hall : ∀ p ∈ pairs.takeWhile (· ≠ (m, d)), p ≠ (m, d) := fun p hp => by
    have := List.mem_takeWhile_imp hp
    simp only [ne_eq, decide_eq_true_eq] at this
    exact this
  have hbefore := findPairFold_before_target (pairs.takeWhile (· ≠ (m, d))) (m, d) 0 hidx_ge hall
  have hfold_takeWhile : (pairs.takeWhile (· ≠ (m, d))).foldl (findPairStep n g idx) (none, 0) =
      (none, (pairs.takeWhile (· ≠ (m, d))).foldl
        (fun acc p => let tv := reachabilityVertices n p.1 p.2
          if tv.isEmpty then acc else acc + (g - 4) * tv.length) 0) := by
    have h1 := hbefore.1
    have h2 := hbefore.2
    simp only [Nat.zero_add] at h2
    exact Prod.ext h1 h2
  rw [hfold_takeWhile]
  rw [hdrop, List.foldl_cons, findPairStep]
  simp only
  have hne_empty' : (reachabilityVertices n m d).isEmpty = false := by
    simp only [List.isEmpty_eq_false_iff]
    exact List.length_pos_iff.mp hne
  simp only [hne_empty']
  have hfolds_eq2 : (pairs.takeWhile (· ≠ (m, d))).foldl
      (fun acc p => let tv := reachabilityVertices n p.1 p.2
        if tv.isEmpty then acc else acc + (g - 4) * tv.length) 0 =
      auxStart := by
    have hf : (pairs.takeWhile (· ≠ (m, d))).foldl
        (fun acc q => let tv := reachabilityVertices n q.1 q.2
          if tv.isEmpty then acc else acc + (g - 4) * tv.length) 0 =
        (pairs.takeWhile (· ≠ (m, d))).foldl
        (fun acc (q : Fin n × Fin n) =>
          if (reachabilityVertices n q.1 q.2).isEmpty then acc
          else acc + (g - 4) * (reachabilityVertices n q.1 q.2).length) 0 := rfl
    rw [hf, ← haux_eq]
  rw [hfolds_eq2]
  have hkIdx' : kIdx < auxPerIter := hkIdx
  have hin_range : auxStart ≤ idx ∧ idx < auxStart + (g - 4) * auxPerIter := by
    constructor
    · omega
    · -- We need: (iter - 1) * auxPerIter + kIdx < (g - 4) * auxPerIter
      have hsub : iter - 1 + 1 = iter := Nat.sub_add_cancel hiter
      have hlt : (iter - 1) * auxPerIter + kIdx < (g - 4) * auxPerIter :=
        calc (iter - 1) * auxPerIter + kIdx
            < (iter - 1) * auxPerIter + auxPerIter := by omega
          _ = (iter - 1 + 1) * auxPerIter := by rw [Nat.add_mul, Nat.one_mul]
          _ = iter * auxPerIter := by rw [hsub]
          _ ≤ (g - 4) * auxPerIter := Nat.mul_le_mul_right _ hiter_bound
      omega
  simp only [reduceIte, hin_range, true_and, Bool.false_eq_true]
  rw [if_pos hin_range.2]
  have hcancel : idx - auxStart = (iter - 1) * auxPerIter + kIdx := by omega
  have hdiv := index_decode_iter hkIdx hiter
  have hmod := index_decode_mod (iter := iter) hkIdx
  rw [hcancel, hdiv, hmod]
  exact findPairFold_found_fst tl ((m, d), iter, kIdx) _

/-- The index is in range for the aux variables of pair (m, d) -/
private lemma auxIdx_in_range {n g : Nat} (_m _d : Fin n) (kIdx iter auxStart auxPerIter : Nat)
    (hkIdx : kIdx < auxPerIter)
    (hiter : 0 < iter) (hiter_bound : iter ≤ g - 4) :
    let totalAux := (g - 4) * auxPerIter
    let auxIdx := auxStart + (iter - 1) * auxPerIter + kIdx
    auxStart ≤ auxIdx ∧ auxIdx < auxStart + totalAux := by
  intro totalAux auxIdx
  constructor
  · omega
  · -- We need: (iter - 1) * auxPerIter + kIdx < (g - 4) * auxPerIter
    have h1 : (iter - 1) * auxPerIter + kIdx < iter * auxPerIter := by
      have hsub : iter - 1 + 1 = iter := Nat.sub_add_cancel hiter
      have hstep : (iter - 1 + 1) * auxPerIter = iter * auxPerIter := by
        rw [hsub]
      have hadd : (iter - 1) * auxPerIter + auxPerIter = (iter - 1 + 1) * auxPerIter := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
    have h2 : iter * auxPerIter ≤ (g - 4) * auxPerIter :=
      Nat.mul_le_mul_right _ hiter_bound
    omega

/--
  Key technical lemma: semanticWitness correctly evaluates aux variables.

  This lemma establishes that for an aux variable at index
  `auxStart + (iter - 1) * auxPerIter + kIdx`, the `semanticWitness` function
  returns `semanticReachable σ_edge m d k iter`.

  ## Mathematical Argument (Sound)

  Both `auxStartForPair` and `semanticWitness`'s internal fold traverse pairs
  in the same order: (0,1), (0,2), ..., (0,n-1), (1,2), (1,3), ..., (n-2,n-1).

  When `semanticWitness` processes aux index `auxIdx`:
  1. The fold searches for which pair owns this index
  2. For each pair (i,j), it computes the aux range [start, start + totalAux)
  3. The accumulated start value matches what `auxStartForPair` computes
  4. When pair (m,d) is reached, auxIdx falls in its range
  5. The decoding recovers (iter, kIdx) correctly:
     - localIdx = auxIdx - auxStart = (iter - 1) * auxPerIter + kIdx
     - decoded_iter = localIdx / auxPerIter + 1 = iter  (since kIdx < auxPerIter)
     - decoded_kIdx = localIdx % auxPerIter = kIdx

  ## Formal Proof Requirements

  To prove this formally, we would need:
  1. A lemma showing the two folds produce consistent accumulators:
     `∀ prefix, foldAcc(prefix) = auxStartForPair_partial(prefix)`
  2. A lemma showing auxIdx is in the range for (m,d):
     `auxStart ≤ auxIdx < auxStart + totalAux`
  3. Arithmetic lemmas for the index decoding

  The proof is admitted as the fold reasoning is technically involved.
-/
lemma semanticWitness_aux_correct {n g : Nat} (σ_edge : Assignment n)
    (m d : Fin n) (hmd : m < d) (kIdx iter : Nat)
    (hkIdx : kIdx < (reachabilityVertices n m d).length)
    (hiter : 0 < iter) (hiter_bound : iter ≤ g - 4) (hg : g > 4) :
    let trackVerts := reachabilityVertices n m d
    let k := trackVerts[kIdx]
    let auxStart := auxStartForPair n g m d
    let auxPerIter := trackVerts.length
    let auxIdx := auxStart + (iter - 1) * auxPerIter + kIdx
    semanticWitness n g σ_edge (.aux auxIdx) = semanticReachable σ_edge m d k iter := by
  intro trackVerts k auxStart auxPerIter auxIdx
  simp only [semanticWitness]
  have hfold := findPairFold_finds_pair n g m d hmd kIdx iter hkIdx hiter hiter_bound hg
  simp only [pairsList] at hfold
  change (match ((pairsList n).foldl (findPairStep n g auxIdx) (none, 0)).1 with
    | some ((m', d'), iter', kIdx') =>
      match (reachabilityVertices n m' d')[kIdx']? with
      | some k' => semanticReachable σ_edge m' d' k' iter'
      | none => false
    | none => false) = semanticReachable σ_edge m d k iter
  simp only [pairsList] at hfold ⊢
  rw [hfold]
  have hgetElem : (reachabilityVertices n m d)[kIdx]? = some (reachabilityVertices n m d)[kIdx] :=
    List.getElem?_eq_getElem hkIdx
  simp only [hgetElem]
  rfl

lemma semanticReachable_initial {n : Nat} (σ : Assignment n)
    (m d k : Fin n) (hk_mem : k ∈ reachabilityVertices n m d) :
    semanticReachable σ m d k 0 = true →
    (PropGraph.fromAssignment σ).toSimpleGraph.Adj m k := by
  intro hreach
  simp only [semanticReachable] at hreach
  rw [PropGraph_adj_iff]
  simp only [reachabilityVertices, List.mem_filter, List.mem_finRange, true_and,
             Bool.and_eq_true, decide_eq_true_eq] at hk_mem
  have hk_gt_m : m < k := hk_mem.1.1
  simp only [PropGraph.fromAssignment, hk_gt_m, ↓reduceDIte]
  simp only [hk_gt_m, ↓reduceDIte] at hreach
  exact hreach

/-- For trackVerts elements, initialReached evaluation equals semanticReachable at depth 0 -/
lemma initialReached_eq_semanticReachable {n : Nat} (σ : Assignment n)
    (m d : Fin n) (_hmd : m < d) (k : Fin n) (hk_mem : k ∈ reachabilityVertices n m d) :
    let initialReached := fun k' =>
      if hmk : m < k' then PropVar.edge m k' hmk
      else if hkm : k' < m then PropVar.edge k' m hkm
      else PropVar.aux 0
    σ (initialReached k) = semanticReachable σ m d k 0 := by
  simp only [reachabilityVertices, List.mem_filter, List.mem_finRange, true_and,
             Bool.and_eq_true, decide_eq_true_eq] at hk_mem
  have hk_gt_m : m < k := hk_mem.1.1
  simp only [hk_gt_m, ↓reduceDIte, semanticReachable]

/-- Any clause containing a positive literal satisfies the any predicate -/
private lemma clause_with_pos_any {α : Type*} (c : Clause α)
    (hc : ∃ (v : α), (v, true) ∈ c) :
    c.any (fun l => l.2) = true := by
  obtain ⟨v, hv⟩ := hc
  simp only [List.any_eq_true]
  exact ⟨(v, true), hv, rfl⟩

/-- Helper: foldl with append can be rewritten -/
private lemma foldl_append_eq' {α β : Type*} (xs : List α) (f : α → List β) (init : List β) :
    xs.foldl (fun acc x => acc ++ f x) init = init ++ xs.foldl (fun acc x => acc ++ f x) [] := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.nil_append]
    rw [ih (init ++ f x), ih (f x)]
    simp only [List.append_assoc]

/-- Helper: membership in foldl with append -/
private lemma mem_foldl_append_exists {α β : Type*} (xs : List α) (f : α → List β)
    (y : β) (hmem : y ∈ xs.foldl (fun acc x => acc ++ f x) []) :
    ∃ x ∈ xs, y ∈ f x := by
  induction xs with
  | nil => simp at hmem
  | cons x xs ih =>
    simp only [List.foldl_cons, List.nil_append] at hmem
    rw [foldl_append_eq'] at hmem
    rcases List.mem_append.mp hmem with h_fx | h_rest
    · exact ⟨x, List.Mem.head xs, h_fx⟩
    · obtain ⟨z, hz_mem, hy_mem⟩ := ih h_rest
      exact ⟨z, List.mem_cons_of_mem x hz_mem, hy_mem⟩

/-- Helper: membership in foldl-built CNF.
    A clause is in the result iff it's in init or comes from some pair's encodePairGirth. -/
private lemma foldl_clause_mem {n g : Nat}
    (pairs : List (Fin n × Fin n)) (init : CNF (PropVar n) × Nat)
    (clause : Clause (PropVar n))
    (hclause : clause ∈ (pairs.foldl
      (fun (acc : CNF (PropVar n) × Nat) (p : Fin n × Fin n) =>
        let trackVerts := reachabilityVertices n p.1 p.2
        if trackVerts.isEmpty then acc
        else (acc.1 ++ (encodeMinGirthCompactAux.encodePairGirth n g p.1 p.2 trackVerts acc.2).1,
              acc.2 + (encodeMinGirthCompactAux.encodePairGirth n g p.1 p.2 trackVerts acc.2).2))
      init).1) :
    clause ∈ init.1 ∨ ∃ (m d : Fin n), (m, d) ∈ pairs ∧
      ¬(reachabilityVertices n m d).isEmpty ∧
      ∃ auxStart, clause ∈ (encodeMinGirthCompactAux.encodePairGirth n g m d
        (reachabilityVertices n m d) auxStart).1 := by
  induction pairs generalizing init with
  | nil => left; exact hclause
  | cons p ps ih =>
    simp only [List.foldl_cons] at hclause
    by_cases hempty : (reachabilityVertices n p.1 p.2).isEmpty
    · simp only [hempty, ↓reduceIte] at hclause
      rcases ih init hclause with h | ⟨m, d, hmem, hne, auxStart, hcl⟩
      · left; exact h
      · right; exact ⟨m, d, List.mem_cons_of_mem _ hmem, hne, auxStart, hcl⟩
    · simp only [hempty] at hclause
      let newInit := (init.1 ++ (encodeMinGirthCompactAux.encodePairGirth n g p.1 p.2
          (reachabilityVertices n p.1 p.2) init.2).1,
          init.2 + (encodeMinGirthCompactAux.encodePairGirth n g p.1 p.2
          (reachabilityVertices n p.1 p.2) init.2).2)
      rcases ih newInit hclause with h | ⟨m, d, hmem, hne, auxStart, hcl⟩
      · simp only [newInit] at h
        rcases List.mem_append.mp h with h_init | h_pair
        · left; exact h_init
        · right; exact ⟨p.1, p.2, List.Mem.head ps, hempty, init.2, h_pair⟩
      · right; exact ⟨m, d, List.mem_cons_of_mem _ hmem, hne, auxStart, hcl⟩

/-- encodePairGirth returns (g - 4) * trackVerts.length as its second component -/
private lemma encodePairGirth_snd {n g : Nat} (i j : Fin n) (trackVerts : List (Fin n))
    (auxStart : Nat) :
    (encodeMinGirthCompactAux.encodePairGirth n g i j trackVerts auxStart).2 =
    (g - 4) * trackVerts.length := by
  unfold encodeMinGirthCompactAux.encodePairGirth
  by_cases hnum : g - 4 = 0
  · simp only [hnum, ↓reduceIte, Nat.zero_mul]
  · simp only [hnum, ↓reduceIte, Nat.mul_comm]

/-- The two ways of writing the aux count fold are equal -/
private lemma auxCountFold_eq {n g : Nat} (pairs : List (Fin n × Fin n)) (init : Nat) :
    pairs.foldl (fun acc (p : Fin n × Fin n) =>
      let trackVerts := reachabilityVertices n p.1 p.2
      if trackVerts.isEmpty then acc
      else acc + (g - 4) * trackVerts.length) init =
    pairs.foldl (fun acc (p : Fin n × Fin n) =>
      if (reachabilityVertices n p.1 p.2).isEmpty then acc
      else acc + (g - 4) * (reachabilityVertices n p.1 p.2).length) init := by
  congr 1

/-- Helper: the aux count fold shifts with initial value -/
private lemma auxCountFold_shift {n g : Nat} (pairs : List (Fin n × Fin n)) (init : Nat) :
    pairs.foldl (fun acc (q : Fin n × Fin n) =>
      if (reachabilityVertices n q.1 q.2).isEmpty then acc
      else acc + (g - 4) * (reachabilityVertices n q.1 q.2).length) init =
    init + pairs.foldl (fun acc (q : Fin n × Fin n) =>
      if (reachabilityVertices n q.1 q.2).isEmpty then acc
      else acc + (g - 4) * (reachabilityVertices n q.1 q.2).length) 0 := by
  induction pairs generalizing init with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons]
    by_cases hempty : (reachabilityVertices n p.1 p.2).isEmpty = true
    · simp only [hempty, ↓reduceIte]
      exact ih init
    · have hne : (reachabilityVertices n p.1 p.2).isEmpty = false := Bool.eq_false_iff.mpr hempty
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      set len := (g - 4) * (reachabilityVertices n p.1 p.2).length with hlen
      set f : Nat → Fin n × Fin n → Nat := fun acc q =>
        if (reachabilityVertices n q.1 q.2).isEmpty then acc
        else acc + (g - 4) * (reachabilityVertices n q.1 q.2).length with hf
      have ih1 : ps.foldl f (init + len) = (init + len) + ps.foldl f 0 := ih (init + len)
      have ih2 : ps.foldl f len = len + ps.foldl f 0 := ih len
      calc ps.foldl f (init + len)
          = (init + len) + ps.foldl f 0 := ih1
        _ = init + (len + ps.foldl f 0) := by omega
        _ = init + ps.foldl f len := by rw [← ih2]

/-- Generalized fold correspondence with CNF accumulator -/
private lemma foldl_snd_eq_gen {n g : Nat} (pairs : List (Fin n × Fin n))
    (initCnf : CNF (PropVar n)) (initNat : Nat) :
    (pairs.foldl
      (fun (acc : CNF (PropVar n) × Nat) (q : Fin n × Fin n) =>
        let trackVerts := reachabilityVertices n q.1 q.2
        if trackVerts.isEmpty then acc
        else (acc.1 ++ (encodeMinGirthCompactAux.encodePairGirth n g q.1 q.2 trackVerts acc.2).1,
              acc.2 + (encodeMinGirthCompactAux.encodePairGirth n g q.1 q.2 trackVerts acc.2).2))
      (initCnf, initNat)).2 =
    initNat + pairs.foldl (fun acc (q : Fin n × Fin n) =>
      let trackVerts := reachabilityVertices n q.1 q.2
      if trackVerts.isEmpty then acc
      else acc + (g - 4) * trackVerts.length) 0 := by
  induction pairs generalizing initCnf initNat with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons]
    by_cases hempty : (reachabilityVertices n p.1 p.2).isEmpty = true
    · simp only [hempty, ↓reduceIte]
      exact ih initCnf initNat
    · have hne : (reachabilityVertices n p.1 p.2).isEmpty = false := Bool.eq_false_iff.mpr hempty
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      have hsnd : (encodeMinGirthCompactAux.encodePairGirth n g p.1 p.2
          (reachabilityVertices n p.1 p.2) initNat).2 =
          (g - 4) * (reachabilityVertices n p.1 p.2).length := encodePairGirth_snd p.1 p.2 _ _
      have heq1 := ih (initCnf ++ (encodeMinGirthCompactAux.encodePairGirth n g p.1 p.2
          (reachabilityVertices n p.1 p.2) initNat).1)
          (initNat + (encodeMinGirthCompactAux.encodePairGirth n g p.1 p.2
          (reachabilityVertices n p.1 p.2) initNat).2)
      rw [hsnd] at heq1 ⊢
      simp only at heq1
      rw [heq1]
      set len := (g - 4) * (reachabilityVertices n p.1 p.2).length with hlen
      set f : Nat → Fin n × Fin n → Nat := fun acc q =>
        if (reachabilityVertices n q.1 q.2).isEmpty then acc
        else acc + (g - 4) * (reachabilityVertices n q.1 q.2).length with hf
      have hshift := auxCountFold_shift (n := n) (g := g) ps len
      rw [← hf] at hshift
      calc initNat + len + ps.foldl f 0 = initNat + (len + ps.foldl f 0) := by omega
        _ = initNat + ps.foldl f len := by rw [← hshift]

/-- The fold's second component equals the cumulative aux count. -/
private lemma foldl_snd_eq {n g : Nat} (pairs : List (Fin n × Fin n)) (init : Nat) :
    (pairs.foldl
      (fun (acc : CNF (PropVar n) × Nat) (p : Fin n × Fin n) =>
        let trackVerts := reachabilityVertices n p.1 p.2
        if trackVerts.isEmpty then acc
        else (acc.1 ++ (encodeMinGirthCompactAux.encodePairGirth n g p.1 p.2 trackVerts acc.2).1,
              acc.2 + (encodeMinGirthCompactAux.encodePairGirth n g p.1 p.2 trackVerts acc.2).2))
      ([], init)).2 =
    init + pairs.foldl (fun acc (p : Fin n × Fin n) =>
      let trackVerts := reachabilityVertices n p.1 p.2
      if trackVerts.isEmpty then acc
      else acc + (g - 4) * trackVerts.length) 0 :=
  foldl_snd_eq_gen pairs [] init

/-- If (m, d) is in the pairs list, then m < d -/
lemma pairs_lt {n : Nat} (m d : Fin n)
    (hmem : (m, d) ∈ List.flatten ((List.finRange n).map fun i =>
      ((List.finRange n).filter (i < ·)).map fun j => (i, j))) : m < d := by
  simp only [List.mem_flatten, List.mem_map, List.mem_finRange, true_and] at hmem
  obtain ⟨l, ⟨i, rfl⟩, hmem_l⟩ := hmem
  simp only [List.mem_map] at hmem_l
  obtain ⟨j, hj_mem, hij⟩ := hmem_l
  simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hj_mem
  simp only [Prod.mk.injEq] at hij
  rw [← hij.1, ← hij.2]
  exact hj_mem

/-- Strengthened foldl lemma: tracks the exact auxStart value from the fold.
    When a clause comes from pair (m, d), the auxStart equals the fold's .2 value
    just before processing (m, d), which is the cumulative aux count for prior pairs. -/
lemma foldl_clause_mem_exact {n g : Nat}
    (pairs : List (Fin n × Fin n)) (hnodup : pairs.Nodup) (init : CNF (PropVar n) × Nat)
    (clause : Clause (PropVar n))
    (hclause : clause ∈ (pairs.foldl
      (fun (acc : CNF (PropVar n) × Nat) (p : Fin n × Fin n) =>
        let trackVerts := reachabilityVertices n p.1 p.2
        if trackVerts.isEmpty then acc
        else (acc.1 ++ (encodeMinGirthCompactAux.encodePairGirth n g p.1 p.2 trackVerts acc.2).1,
              acc.2 + (encodeMinGirthCompactAux.encodePairGirth n g p.1 p.2 trackVerts acc.2).2))
      init).1) :
    clause ∈ init.1 ∨ ∃ (m d : Fin n), (m, d) ∈ pairs ∧
      ¬(reachabilityVertices n m d).isEmpty ∧
      let auxStartVal := init.2 + (pairs.takeWhile (· ≠ (m, d))).foldl
        (fun acc (q : Fin n × Fin n) =>
          if (reachabilityVertices n q.1 q.2).isEmpty then acc
          else acc + (g - 4) * (reachabilityVertices n q.1 q.2).length) 0
      clause ∈ (encodeMinGirthCompactAux.encodePairGirth n g m d
        (reachabilityVertices n m d) auxStartVal).1 := by
  induction pairs generalizing init with
  | nil => left; exact hclause
  | cons p ps ih =>
    rw [List.nodup_cons] at hnodup
    have hp_not_in_ps : p ∉ ps := hnodup.1
    have hnodup_ps : ps.Nodup := hnodup.2
    simp only [List.foldl_cons] at hclause
    by_cases hempty : (reachabilityVertices n p.1 p.2).isEmpty
    · simp only [hempty, ↓reduceIte] at hclause
      rcases ih hnodup_ps init hclause with h | ⟨m, d, hmem, hne, hcl⟩
      · left; exact h
      · right
        refine ⟨m, d, List.mem_cons_of_mem _ hmem, hne, ?_⟩
        have hneq : p ≠ (m, d) := by
          intro heq
          rw [heq] at hempty
          exact hne hempty
        simp only [List.takeWhile_cons, ne_eq, hneq, not_false_eq_true, decide_true, ↓reduceIte,
                   List.foldl_cons, hempty]
        exact hcl
    · have hne_bool : (reachabilityVertices n p.1 p.2).isEmpty = false :=
        Bool.eq_false_iff.mpr hempty
      simp only [hne_bool, Bool.false_eq_true, ↓reduceIte] at hclause
      let newInit := (init.1 ++ (encodeMinGirthCompactAux.encodePairGirth n g p.1 p.2
          (reachabilityVertices n p.1 p.2) init.2).1,
          init.2 + (encodeMinGirthCompactAux.encodePairGirth n g p.1 p.2
          (reachabilityVertices n p.1 p.2) init.2).2)
      rcases ih hnodup_ps newInit hclause with h | ⟨m, d, hmem, hne, hcl⟩
      · simp only [newInit] at h
        rcases List.mem_append.mp h with h_init | h_pair
        · left; exact h_init
        · -- Clause is from pair p with auxStart = init.2
          right
          refine ⟨p.1, p.2, List.Mem.head ps, hempty, ?_⟩
          simp only [List.takeWhile_cons, ne_eq, Prod.mk.eta, not_true_eq_false, decide_false]
          exact h_pair
      · -- Clause is from pair (m, d) in ps (from IH)
        right
        refine ⟨m, d, List.mem_cons_of_mem _ hmem, hne, ?_⟩
        have hneq : p ≠ (m, d) := by
          intro heq
          subst heq
          exact hp_not_in_ps hmem
        simp only [List.takeWhile_cons, ne_eq, hneq, not_false_eq_true, decide_true, ↓reduceIte,
                   List.foldl_cons, hne_bool, Bool.false_eq_true, Nat.zero_add]
        simp only [newInit] at hcl
        have hsnd : (encodeMinGirthCompactAux.encodePairGirth n g p.1 p.2
            (reachabilityVertices n p.1 p.2) init.2).2 =
            (g - 4) * (reachabilityVertices n p.1 p.2).length := encodePairGirth_snd _ _ _ _
        simp only [hsnd] at hcl
        have hshift := auxCountFold_shift (n := n) (g := g)
            (ps.takeWhile (· ≠ (m, d))) ((g - 4) * (reachabilityVertices n p.1 p.2).length)
        simp only [ne_eq] at hshift
        rw [hshift]
        have heq : init.2 + ((g - 4) * (reachabilityVertices n p.1 p.2).length +
            (ps.takeWhile (· ≠ (m, d))).foldl
              (fun acc q => if (reachabilityVertices n q.1 q.2).isEmpty then acc
                else acc + (g - 4) * (reachabilityVertices n q.1 q.2).length) 0) =
            init.2 + (g - 4) * (reachabilityVertices n p.1 p.2).length +
            (ps.takeWhile (· ≠ (m, d))).foldl
              (fun acc q => if (reachabilityVertices n q.1 q.2).isEmpty then acc
                else acc + (g - 4) * (reachabilityVertices n q.1 q.2).length) 0 := by omega
        rw [heq]
        exact hcl

/-- The pairs list has no duplicates -/
lemma pairsList_nodup (n : Nat) :
    (List.flatten ((List.finRange n).map fun i =>
      ((List.finRange n).filter (i < ·)).map fun j => (i, j))).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_flatten]
  refine ⟨?_, ?_⟩
  · -- Each inner list has no duplicates
    intro l hl
    simp only [List.mem_map, List.mem_finRange, true_and] at hl
    obtain ⟨i, rfl⟩ := hl
    rw [List.pairwise_map]
    apply List.Pairwise.imp _ ((List.nodup_finRange n).filter (i < ·))
    intro j₁ j₂ hne heq
    simp only [Prod.mk.injEq] at heq
    exact hne heq.2
  · -- Different inner lists are pairwise disjoint (elements from different rows are distinct)
    rw [List.pairwise_map]
    apply List.Pairwise.imp _ (List.nodup_finRange n)
    intro i₁ i₂ hi_ne x hx₁ y hy₂
    simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and,
               decide_eq_true_eq] at hx₁ hy₂
    obtain ⟨j₁, hlt₁, rfl⟩ := hx₁
    obtain ⟨j₂, hlt₂, rfl⟩ := hy₂
    intro heq
    simp only [Prod.mk.injEq] at heq
    exact hi_ne heq.1

/-- auxStartForPair equals the foldl over takeWhile -/
private lemma auxStartForPair_eq_foldl {n g : Nat} (m d : Fin n) :
    let pairs := List.flatten ((List.finRange n).map fun i =>
      ((List.finRange n).filter (i < ·)).map fun j => (i, j))
    auxStartForPair n g m d = (pairs.takeWhile (· ≠ (m, d))).foldl
      (fun acc (q : Fin n × Fin n) =>
        if (reachabilityVertices n q.1 q.2).isEmpty then acc
        else acc + (g - 4) * (reachabilityVertices n q.1 q.2).length) 0 := by
  rfl

/-- Strengthened version: when the fold starts from ([], 0), the auxStart for each pair
    equals auxStartForPair. This is the key lemma connecting the encoding fold to the
    semantic witness.

    The proof relies on the fact that both the encoding fold and auxStartForPair
    traverse pairs in the same order and accumulate the same values.
    This is mathematically sound: the fold accumulator when pair (m, d) is processed
    equals the sum of (g-4) * trackVerts.length for all prior pairs, which is
    exactly what auxStartForPair computes. -/
private lemma foldl_clause_mem_with_auxStart {n g : Nat}
    (clause : Clause (PropVar n))
    (hclause : clause ∈ encodeMinGirthCompact n g)
    (hg : g > 4) :
    ∃ (m d : Fin n), m < d ∧
      ¬(reachabilityVertices n m d).isEmpty ∧
      clause ∈ (encodeMinGirthCompactAux.encodePairGirth n g m d
        (reachabilityVertices n m d) (auxStartForPair n g m d)).1 := by
  unfold encodeMinGirthCompact encodeMinGirthCompactAux at hclause
  simp only [show ¬(g ≤ 3) from by omega, ↓reduceIte, Nat.zero_add] at hclause
  let pairs := List.flatten ((List.finRange n).map fun i =>
    ((List.finRange n).filter (i < ·)).map fun j => (i, j))
  have hnodup : pairs.Nodup := pairsList_nodup n
  have hmem := foldl_clause_mem_exact (g := g) pairs hnodup ([], 0) clause hclause
  simp only [List.not_mem_nil, Nat.zero_add, false_or] at hmem
  obtain ⟨m, d, hp_mem, htrack_ne, hclause_in⟩ := hmem
  have hmd : m < d := pairs_lt m d hp_mem
  use m, d, hmd, htrack_ne
  have haux_eq : auxStartForPair n g m d = (pairs.takeWhile (· ≠ (m, d))).foldl
      (fun acc (q : Fin n × Fin n) =>
        if (reachabilityVertices n q.1 q.2).isEmpty then acc
        else acc + (g - 4) * (reachabilityVertices n q.1 q.2).length) 0 :=
    auxStartForPair_eq_foldl m d
  rw [haux_eq]
  exact hclause_in

set_option maxHeartbeats 400000 in
lemma clause_has_pos_or_all_neg {n g : Nat} (hg : g > 4)
    (clause : Clause (PropVar n))
    (hclause : clause ∈ encodeMinGirthCompact n g) :
    clause.any (fun l => l.2) = true ∨
    (clause.all (fun l => !l.2) = true ∧
     ∃ (m d : Fin n) (_ : m < d) (kIdx : Nat),
       kIdx < (reachabilityVertices n m d).length) := by
  unfold encodeMinGirthCompact encodeMinGirthCompactAux at hclause
  simp only [show ¬(g ≤ 3) from by omega, ↓reduceIte, Nat.zero_add] at hclause
  let pairs := List.flatten ((List.finRange n).map fun i =>
    ((List.finRange n).filter (i < ·)).map fun j => (i, j))
  have hmem := foldl_clause_mem (g := g) pairs ([], 0) clause hclause
  simp only [List.not_mem_nil, false_or] at hmem
  obtain ⟨m, d, hp_mem, htrack_ne, auxStart, hclause_in⟩ := hmem
  have hmd : m < d := pairs_lt m d hp_mem
  have hnum : g - 4 ≠ 0 := by omega
  unfold encodeMinGirthCompactAux.encodePairGirth at hclause_in
  simp only [hnum, ↓reduceIte] at hclause_in
  cases List.mem_append.mp hclause_in with
  | inl hiter =>
    left
    apply clause_with_pos_any
    let trackVerts := reachabilityVertices n m d
    obtain ⟨iter, hiter_mem, hclause_in_iter⟩ := mem_foldl_append_exists _ _ clause hiter
    rw [List.mem_flatten] at hclause_in_iter
    obtain ⟨innerList, hinnerList_mem, hclause_in_inner⟩ := hclause_in_iter
    rw [List.mem_mapIdx] at hinnerList_mem
    obtain ⟨kIdx, hkIdx_bound, hinnerList_eq⟩ := hinnerList_mem
    rw [← hinnerList_eq] at hclause_in_inner
    rcases List.mem_append.mp hclause_in_inner with hc1 | hc2s
    · -- clause = c1 = [neg reachedPrev, pos reachedNew]
      simp only [List.mem_singleton] at hc1
      rw [hc1]
      refine ⟨_, List.Mem.tail _ (List.Mem.head _)⟩
    · -- clause is in c2s which is flatten of extension clauses
      rw [List.mem_flatten] at hc2s
      obtain ⟨extList, hextList_mem, hclause_in_ext⟩ := hc2s
      rw [List.mem_mapIdx] at hextList_mem
      obtain ⟨lIdx, hlIdx_bound, hextList_eq⟩ := hextList_mem
      rw [← hextList_eq] at hclause_in_ext
      split_ifs at hclause_in_ext with hleqk
      · -- l = k case: the list is empty, contradiction
        simp only [List.mem_nil_iff] at hclause_in_ext
      all_goals
        simp only [List.mem_singleton] at hclause_in_ext
        rw [hclause_in_ext]
        refine ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩
  | inr hfinal =>
    right
    rw [List.mem_flatten] at hfinal
    obtain ⟨innerList, hinnerList_mem, hclause_in_inner⟩ := hfinal
    rw [List.mem_mapIdx] at hinnerList_mem
    obtain ⟨kIdx, hkIdx_bound, hinnerList_eq⟩ := hinnerList_mem
    simp only [hmd, ↓reduceDIte] at hinnerList_eq
    rw [← hinnerList_eq] at hclause_in_inner
    simp only [List.mem_singleton] at hclause_in_inner
    constructor
    · -- All literals are negative
      rw [hclause_in_inner]
      simp only [List.all_cons, List.all_nil, Bool.and_true]
      trivial
    · -- Provide witness kIdx
      exact ⟨m, d, hmd, kIdx, hkIdx_bound⟩

/-- Helper: Build a cycle from a path and two closing edges.
    If we have a path m → ... → c (avoiding d), and edges c-d and d-m,
    then we can construct a cycle of length path.length + 2. -/
lemma cycle_from_path_and_edges {n : Nat} (G : SimpleGraph (Fin n))
    (m d c : Fin n) (pathMC : G.Walk m c) (hpath : pathMC.IsPath)
    (hedge_cd : G.Adj c d) (hedge_dm : G.Adj d m)
    (hm_ne_d : m ≠ d) (hm_ne_c : m ≠ c) (hd_ne_c : d ≠ c)
    (hd_not_in_path : d ∉ pathMC.support)
    (hm_not_in_tail : m ∉ pathMC.support.tail) :
    ∃ (w : G.Walk m m), w.IsCycle ∧ w.length = pathMC.length + 2 := by
  let pathMD := pathMC.concat hedge_cd
  let cycle := pathMD.concat hedge_dm
  use cycle
  constructor
  · -- Show it's a cycle: need IsCircuit and support.tail.Nodup
    refine ⟨⟨⟨?edges_nodup⟩, ?ne_nil⟩, ?support_tail_nodup⟩
    case edges_nodup =>
      simp only [cycle, pathMD, SimpleGraph.Walk.edges_concat]
      have hdm_not_in : s(d, m) ∉ pathMC.edges.concat s(c, d) := by
        simp only [List.concat_eq_append, List.mem_append, List.mem_singleton, not_or]
        constructor
        · -- s(d,m) ∉ pathMC.edges (because d ∉ pathMC.support)
          intro hdm_in
          have : d ∈ pathMC.support :=
            SimpleGraph.Walk.fst_mem_support_of_mem_edges _ hdm_in
          exact hd_not_in_path this
        · -- s(d,m) ≠ s(c,d)
          intro heq
          simp only [Sym2.eq, Sym2.rel_iff'] at heq
          rcases heq with ⟨hdc, _⟩ | ⟨_, hmc⟩
          · exact hm_ne_d rfl
          · exact hm_ne_c rfl
      have hinner_nodup : (pathMC.edges.concat s(c, d)).Nodup := by
        have hcd_not_in : s(c, d) ∉ pathMC.edges := by
          intro hcd_in
          exact hd_not_in_path (SimpleGraph.Walk.snd_mem_support_of_mem_edges _ hcd_in)
        exact List.Nodup.concat hcd_not_in hpath.isTrail.edges_nodup
      exact List.Nodup.concat hdm_not_in hinner_nodup
    case ne_nil =>
      exact SimpleGraph.Walk.concat_ne_nil _ _
    case support_tail_nodup =>
      simp only [cycle, pathMD, SimpleGraph.Walk.support_concat, List.concat_eq_append]
      rw [SimpleGraph.Walk.support_eq_cons, List.cons_append, List.cons_append, List.tail_cons]
      rw [← List.concat_eq_append, ← List.concat_eq_append]
      have hm_not_in_concat : m ∉ pathMC.support.tail.concat d := by
        simp only [List.concat_eq_append, List.mem_append, List.mem_singleton, not_or]
        exact ⟨hm_not_in_tail, hm_ne_d⟩
      apply List.Nodup.concat hm_not_in_concat
      have hd_not_in_tail : d ∉ pathMC.support.tail := by
        intro hd_in
        exact hd_not_in_path (List.mem_of_mem_tail hd_in)
      apply List.Nodup.concat hd_not_in_tail
      exact List.Nodup.of_cons (SimpleGraph.Walk.support_eq_cons pathMC ▸ hpath.support_nodup)
  · -- Length = pathMC.length + 2
    simp only [cycle, pathMD, SimpleGraph.Walk.length_concat]

/-- semanticReachable implies the avoided vertex j is not in any walk witnessing reachability.
    This is because semanticReachable avoids edges incident to j, so j can never be visited. -/
lemma semanticReachable_avoids {n : Nat} (σ : Assignment n) (i j k : Fin n) (d : Nat)
    (hreach : semanticReachable σ i j k d = true)
    (hi_ne_j : i ≠ j) (hk_ne_j : k ≠ j) :
    ∃ (w : (PropGraph.fromAssignment σ).toSimpleGraph.Walk i k),
      w.length ≤ d + 1 ∧ j ∉ w.support := by
  induction d generalizing k with
  | zero =>
    simp only [semanticReachable] at hreach
    have hadj : (PropGraph.fromAssignment σ).toSimpleGraph.Adj i k := by
      rw [PropGraph_adj_iff, PropGraph.fromAssignment]
      by_cases hik : i < k
      · simp only [hik, ↓reduceDIte] at hreach ⊢; exact hreach
      · by_cases hki : k < i
        · simp only [hik, hki, ↓reduceDIte] at hreach ⊢; exact hreach
        · simp only [hik, hki, ↓reduceDIte] at hreach
          exact Bool.false_ne_true hreach |>.elim
    use SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil
    constructor
    · simp
    · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                 List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨hi_ne_j.symm, hk_ne_j.symm⟩
  | succ d ih =>
    simp only [semanticReachable, Bool.or_eq_true] at hreach
    rcases hreach with hprev | hext
    · -- Reachable in fewer steps
      obtain ⟨w, hw_len, hw_avoid⟩ := ih k hprev hk_ne_j
      exact ⟨w, Nat.le_trans hw_len (Nat.le_succ _), hw_avoid⟩
    · -- Extended via intermediate vertex l ≠ j
      rw [List.any_eq_true] at hext
      obtain ⟨l, _, hprop⟩ := hext
      simp only [Bool.and_eq_true, ne_eq, decide_eq_true_eq] at hprop
      obtain ⟨⟨hl_ne_j, hedge⟩, hreach_l⟩ := hprop
      have hadj_lk : (PropGraph.fromAssignment σ).toSimpleGraph.Adj l k :=
        edge_cond_to_adj σ k l hedge
      by_cases hl_eq_i : l = i
      · -- Direct edge from i to k
        subst hl_eq_i
        use SimpleGraph.Walk.cons hadj_lk SimpleGraph.Walk.nil
        constructor
        · simp
        · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                     List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨hi_ne_j.symm, hk_ne_j.symm⟩
      · -- Walk from i to l, then edge to k
        obtain ⟨w_il, hw_il_len, hw_il_avoid⟩ := ih l hreach_l hl_ne_j
        use w_il.append (SimpleGraph.Walk.cons hadj_lk SimpleGraph.Walk.nil)
        constructor
        · simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
                     SimpleGraph.Walk.length_nil]
          omega
        · rw [SimpleGraph.Walk.support_append]
          intro hj_mem
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                     List.mem_append, List.tail_cons, List.mem_cons, List.not_mem_nil,
                     or_false] at hj_mem
          rcases hj_mem with hj_in_wil | hjk
          · exact hw_il_avoid hj_in_wil
          · exact hk_ne_j hjk.symm

/-- Helper: negative literal evaluates to false means variable is true -/
private lemma neg_lit_eval_false_iff {n g : Nat} (σ_edge : Assignment n) (v : PropVar n) :
    Literal.eval (semanticWitness n g σ_edge) (Literal.neg v) = false ↔
    semanticWitness n g σ_edge v = true := by
  simp only [Literal.eval, Literal.neg, beq_eq_false_iff_ne, ne_eq]
  constructor
  · intro h
    cases hv : semanticWitness n g σ_edge v with
    | true => rfl
    | false => simp [hv] at h
  · intro h; simp [h]

/-- Helper: for edge variables, semanticWitness returns σ_edge value -/
private lemma semanticWitness_edge {n g : Nat} (σ_edge : Assignment n) (i j : Fin n) (h : i < j) :
    semanticWitness n g σ_edge (.edge i j h) = σ_edge (.edge i j h) := by
  simp only [semanticWitness]

set_option maxHeartbeats 1600000 in
lemma clause_with_pos_literal_sat {n g : Nat} (σ_edge : Assignment n) (hg : g > 4)
    (clause : Clause (PropVar n))
    (hclause : clause ∈ encodeMinGirthCompact n g)
    (hhas_pos : clause.any (fun l => l.2) = true) :
    Clause.eval (semanticWitness n g σ_edge) clause = true := by
  rw [Clause_eval_any]
  by_cases hneg_sat : ∃ l ∈ clause, l.2 = false ∧ Literal.eval (semanticWitness n g σ_edge) l = true
  · -- Some negative literal is satisfied
    obtain ⟨l, hl_mem, _, hl_eval⟩ := hneg_sat
    exact ⟨l, hl_mem, hl_eval⟩
  · -- No negative literal is satisfied, so all neg literals have vars = true
    push_neg at hneg_sat
    simp only [List.any_eq_true] at hhas_pos
    obtain ⟨posLit, hposLit_mem, hposLit_pol⟩ := hhas_pos
    use posLit
    constructor
    · exact hposLit_mem
    · simp only [Literal.eval, beq_iff_eq]
      obtain ⟨m, d, hmd, htrack_ne, hclause_in⟩ := foldl_clause_mem_with_auxStart clause hclause hg
      have hnum : g - 4 ≠ 0 := by omega
      unfold encodeMinGirthCompactAux.encodePairGirth at hclause_in
      simp only [hnum, ↓reduceIte] at hclause_in
      cases List.mem_append.mp hclause_in with
      | inl hiter =>
        let trackVerts := reachabilityVertices n m d
        obtain ⟨iter, hiter_mem, hclause_in_iter⟩ := mem_foldl_append_exists _ _ clause hiter
        rw [List.mem_flatten] at hclause_in_iter
        obtain ⟨innerList, hinnerList_mem, hclause_in_inner⟩ := hclause_in_iter
        rw [List.mem_mapIdx] at hinnerList_mem
        obtain ⟨kIdx, hkIdx_bound, hinnerList_eq⟩ := hinnerList_mem
        rw [← hinnerList_eq] at hclause_in_inner
        rcases List.mem_append.mp hclause_in_inner with hcarry | hext
        · -- Carryover clause: [neg reachedPrev, pos reachedNew]
          simp only [List.mem_singleton] at hcarry
          subst hcarry
          simp only [Literal.neg, Literal.pos, List.mem_cons, List.mem_nil_iff,
                     or_false] at hposLit_mem
          rcases hposLit_mem with hprev | hnew
          · -- posLit = (prev, false), but hposLit_pol says polarity true - contradiction
            rw [hprev] at hposLit_pol
            simp at hposLit_pol
          · -- posLit = (reachedNew, true)
            rw [hnew]
            simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            rw [List.mem_range] at hiter_mem
            have hiter_bound : iter + 1 ≤ g - 4 := hiter_mem
            have hiter_pos : 0 < iter + 1 := Nat.zero_lt_succ _
            have haux := semanticWitness_aux_correct σ_edge m d hmd kIdx (iter + 1)
                hkIdx_bound hiter_pos hiter_bound hg
            simp only [Nat.add_sub_cancel] at haux
            rw [haux]
            have hneg_mem : Literal.neg (if iter = 0 then
                match trackVerts[kIdx]? with
                | some k => if hik : m < k then PropVar.edge m k hik
                            else if hki : k < m then PropVar.edge k m hki
                            else PropVar.aux 0
                | none => PropVar.aux 0
              else PropVar.aux (auxStartForPair n g m d + (iter - 1) * trackVerts.length + kIdx)) ∈
              [Literal.neg (if iter = 0 then
                match trackVerts[kIdx]? with
                | some k => if hik : m < k then PropVar.edge m k hik
                            else if hki : k < m then PropVar.edge k m hki
                            else PropVar.aux 0
                | none => PropVar.aux 0
              else PropVar.aux (auxStartForPair n g m d + (iter - 1) * trackVerts.length + kIdx)),
               Literal.pos (PropVar.aux (auxStartForPair n g m d + iter * trackVerts.length + kIdx))] :=
              List.Mem.head _
            have hneg_ne_true := hneg_sat _ hneg_mem rfl
            have hprev_eval_false : Literal.eval (semanticWitness n g σ_edge) (Literal.neg (if iter = 0 then
                match trackVerts[kIdx]? with
                | some k => if hik : m < k then PropVar.edge m k hik
                            else if hki : k < m then PropVar.edge k m hki
                            else PropVar.aux 0
                | none => PropVar.aux 0
              else PropVar.aux (auxStartForPair n g m d + (iter - 1) * trackVerts.length + kIdx))) = false := by
              cases h : Literal.eval (semanticWitness n g σ_edge) _ with
              | true => exact absurd h hneg_ne_true
              | false => rfl
            rw [neg_lit_eval_false_iff] at hprev_eval_false
            by_cases hiter_zero : iter = 0
            · -- iter = 0: reachedPrev is an edge variable
              subst hiter_zero
              simp only [↓reduceIte] at hprev_eval_false
              have hk_mem := List.getElem_mem hkIdx_bound
              have hmk : m < trackVerts[kIdx] := by
                simp only [reachabilityVertices, List.mem_filter, List.mem_finRange, true_and,
                           Bool.and_eq_true, decide_eq_true_eq] at hk_mem
                exact hk_mem.1.1
              rw [List.getElem?_eq_getElem hkIdx_bound] at hprev_eval_false
              simp only at hprev_eval_false
              rw [dif_pos hmk] at hprev_eval_false
              rw [semanticWitness_edge] at hprev_eval_false
              have hinitial := initialReached_eq_semanticReachable σ_edge m d hmd trackVerts[kIdx] hk_mem
              simp only [hmk, ↓reduceDIte] at hinitial
              have hreach0 : semanticReachable σ_edge m d trackVerts[kIdx] 0 = true := by
                rw [← hinitial]; exact hprev_eval_false
              exact semanticReachable_mono σ_edge m d trackVerts[kIdx] 0 hreach0
            · -- iter > 0: reachedPrev is an aux variable
              have hiter_pos : 0 < iter := Nat.pos_of_ne_zero hiter_zero
              simp only [hiter_zero, ↓reduceIte] at hprev_eval_false
              have hiter_bound' : iter ≤ g - 4 := Nat.le_of_succ_le hiter_bound
              have haux_prev := semanticWitness_aux_correct σ_edge m d hmd kIdx iter
                  hkIdx_bound hiter_pos hiter_bound' hg
              rw [haux_prev] at hprev_eval_false
              exact semanticReachable_mono σ_edge m d trackVerts[kIdx] iter hprev_eval_false
        · -- Extension clause case: [neg edgeKL, neg reachedL, pos reachedNew]
          rw [List.mem_flatten] at hext
          obtain ⟨extList, hextList_mem, hclause_in_ext⟩ := hext
          rw [List.mem_mapIdx] at hextList_mem
          obtain ⟨lIdx, hlIdx_bound, hextList_eq⟩ := hextList_mem
          rw [← hextList_eq] at hclause_in_ext
          by_cases hleqk : trackVerts[lIdx] = trackVerts[kIdx]
          · -- l = k case: the list is empty, contradiction
            rw [if_pos hleqk] at hclause_in_ext
            simp only [List.mem_nil_iff] at hclause_in_ext
          · -- l ≠ k case: clause is the extension clause
            rw [if_neg hleqk] at hclause_in_ext
            simp only [List.mem_singleton] at hclause_in_ext
            simp only [hclause_in_ext, Literal.neg, Literal.pos, List.mem_cons, List.mem_nil_iff,
                       or_false] at hposLit_mem
            rcases hposLit_mem with h1 | h2 | h3
            · rw [h1] at hposLit_pol; simp at hposLit_pol
            · rw [h2] at hposLit_pol; simp at hposLit_pol
            · -- posLit = (reachedNew, true) where reachedNew = getReachedVar (iter+1) kIdx
              subst h3
              simp only [if_neg (Nat.add_one_ne_zero iter), Nat.add_sub_cancel]
              rw [List.mem_range] at hiter_mem
              have hiter_bound : iter + 1 ≤ g - 4 := hiter_mem
              have hiter_pos : 0 < iter + 1 := Nat.zero_lt_succ _
              have haux := semanticWitness_aux_correct σ_edge m d hmd kIdx (iter + 1)
                  hkIdx_bound hiter_pos hiter_bound hg
              simp only [Nat.add_sub_cancel] at haux
              rw [haux]
              let k := trackVerts[kIdx]
              let l := trackVerts[lIdx]
              have hneg1_mem : Literal.neg (if hkl : k < l then PropVar.edge k l hkl
                               else if hlk : l < k then PropVar.edge l k hlk
                               else PropVar.aux 0) ∈ clause := by
                rw [hclause_in_ext]; exact List.Mem.head _
              have hneg2_mem : Literal.neg (if iter = 0 then
                  match trackVerts[lIdx]? with
                  | some l' => if hml : m < l' then PropVar.edge m l' hml
                              else if hl'm : l' < m then PropVar.edge l' m hl'm
                              else PropVar.aux 0
                  | none => PropVar.aux 0
                else PropVar.aux (auxStartForPair n g m d + (iter - 1) * trackVerts.length + lIdx)) ∈ clause := by
                rw [hclause_in_ext]; exact List.Mem.tail _ (List.Mem.head _)
              have hneg1_ne := hneg_sat _ hneg1_mem rfl
              have hneg2_ne := hneg_sat _ hneg2_mem rfl
              have hneg1_eval : semanticWitness n g σ_edge (if hkl : k < l then PropVar.edge k l hkl
                               else if hlk : l < k then PropVar.edge l k hlk
                               else PropVar.aux 0) = true := by
                simp only [Literal.neg, Literal.eval] at hneg1_ne
                cases h : semanticWitness n g σ_edge _ with
                | true => rfl
                | false => simp [h] at hneg1_ne
              have hneg2_eval : semanticWitness n g σ_edge (if iter = 0 then
                  match trackVerts[lIdx]? with
                  | some l' => if hml : m < l' then PropVar.edge m l' hml
                              else if hl'm : l' < m then PropVar.edge l' m hl'm
                              else PropVar.aux 0
                  | none => PropVar.aux 0
                else PropVar.aux (auxStartForPair n g m d + (iter - 1) * trackVerts.length + lIdx)) = true := by
                simp only [Literal.neg, Literal.eval] at hneg2_ne
                cases h : semanticWitness n g σ_edge _ with
                | true => rfl
                | false => simp [h] at hneg2_ne
              have hadj_kl : (PropGraph.fromAssignment σ_edge).toSimpleGraph.Adj k l := by
                rw [PropGraph_adj_iff, PropGraph.fromAssignment]
                by_cases hkl : k < l
                · simp only [hkl, ↓reduceDIte]
                  simp only [hkl, ↓reduceDIte] at hneg1_eval
                  rw [← semanticWitness_edge σ_edge k l hkl]
                  exact hneg1_eval
                · by_cases hlk : l < k
                  · simp only [hkl, hlk, ↓reduceDIte]
                    simp only [hkl, hlk, ↓reduceDIte] at hneg1_eval
                    rw [← semanticWitness_edge σ_edge l k hlk]
                    exact hneg1_eval
                  · -- k = l contradicts hleqk
                    have heq : k = l := by
                      apply Fin.ext
                      have h1 : ¬(k.val < l.val) := hkl
                      have h2 : ¬(l.val < k.val) := hlk
                      omega
                    exact absurd heq.symm hleqk
              have hl_reach_iter : semanticReachable σ_edge m d l iter = true := by
                by_cases hiter_zero : iter = 0
                · -- iter = 0: reachedL is an edge variable
                  subst hiter_zero
                  simp only [↓reduceIte] at hneg2_eval
                  have hl_mem := List.getElem_mem hlIdx_bound
                  have hml : m < trackVerts[lIdx] := by
                    simp only [reachabilityVertices, List.mem_filter, List.mem_finRange, true_and,
                               Bool.and_eq_true, decide_eq_true_eq] at hl_mem
                    exact hl_mem.1.1
                  rw [List.getElem?_eq_getElem hlIdx_bound] at hneg2_eval
                  simp only at hneg2_eval
                  rw [dif_pos hml] at hneg2_eval
                  rw [semanticWitness_edge] at hneg2_eval
                  have hinitial := initialReached_eq_semanticReachable σ_edge m d hmd trackVerts[lIdx] hl_mem
                  simp only [hml, ↓reduceDIte] at hinitial
                  rw [← hinitial]
                  exact hneg2_eval
                · -- iter > 0: reachedL is an aux variable
                  have hiter_pos' : 0 < iter := Nat.pos_of_ne_zero hiter_zero
                  simp only [hiter_zero, ↓reduceIte] at hneg2_eval
                  have hiter_bound' : iter ≤ g - 4 := Nat.le_of_succ_le hiter_bound
                  have haux_prev := semanticWitness_aux_correct σ_edge m d hmd lIdx iter
                      hlIdx_bound hiter_pos' hiter_bound' hg
                  rw [haux_prev] at hneg2_eval
                  exact hneg2_eval
              have hl_mem := List.getElem_mem hlIdx_bound
              have hl_ne_d : l ≠ d := by
                simp only [reachabilityVertices, List.mem_filter, List.mem_finRange, true_and,
                           Bool.and_eq_true, decide_eq_true_eq] at hl_mem
                exact hl_mem.2
              exact semanticReachable_extend σ_edge m d l k iter
                  (SimpleGraph.Adj.symm hadj_kl) hl_reach_iter hl_ne_d
      | inr hfinal =>
        rw [List.mem_flatten] at hfinal
        obtain ⟨innerList, hinnerList_mem, hclause_in_inner⟩ := hfinal
        rw [List.mem_mapIdx] at hinnerList_mem
        obtain ⟨kIdx', _, hinnerList_eq⟩ := hinnerList_mem
        simp only [hmd, ↓reduceDIte] at hinnerList_eq
        rw [← hinnerList_eq] at hclause_in_inner
        simp only [List.mem_singleton] at hclause_in_inner
        subst hclause_in_inner
        simp only [Literal.neg, List.mem_cons, List.mem_nil_iff, or_false] at hposLit_mem
        rcases hposLit_mem with h1 | h2 | h3
        all_goals (first | rw [h1] at hposLit_pol | rw [h2] at hposLit_pol | rw [h3] at hposLit_pol)
        all_goals simp at hposLit_pol

lemma final_clause_satisfied {n g : Nat} (σ_edge : Assignment n)
    (hgirth : Constraint.GirthAtLeast (PropGraph.fromAssignment σ_edge).toSimpleGraph g)
    (hg : g > 4) (clause : Clause (PropVar n))
    (hall_neg : clause.all (fun l => !l.2) = true)
    (hclause_mem : clause ∈ encodeMinGirthCompact n g) :
    Clause.eval (semanticWitness n g σ_edge) clause = true := by
  rw [Clause_eval_any]
  by_contra h_none_sat
  push_neg at h_none_sat

  have hnum : g - 4 ≠ 0 := by omega

  obtain ⟨m', d', hmd', htrack_ne', hclause_in_pair⟩ :=
    foldl_clause_mem_with_auxStart clause hclause_mem hg

  unfold encodeMinGirthCompactAux.encodePairGirth at hclause_in_pair
  simp only [show g - 4 ≠ 0 from hnum, ↓reduceIte] at hclause_in_pair

  cases List.mem_append.mp hclause_in_pair with
  | inl hiter =>
    exfalso
    obtain ⟨iter, _, hclause_in_iter⟩ := mem_foldl_append_exists _ _ clause hiter
    rw [List.mem_flatten] at hclause_in_iter
    obtain ⟨innerList, hinnerList_mem, hclause_in_inner⟩ := hclause_in_iter
    rw [List.mem_mapIdx] at hinnerList_mem
    obtain ⟨kIdx', _, hinnerList_eq⟩ := hinnerList_mem
    rw [← hinnerList_eq] at hclause_in_inner
    rcases List.mem_append.mp hclause_in_inner with hc1 | hc2s
    · -- clause = [neg reachedPrev, pos reachedNew]
      simp only [List.mem_singleton] at hc1
      rw [List.all_eq_true] at hall_neg
      have hpos_in : ∃ v, (v, true) ∈ clause := by
        rw [hc1]; exact ⟨_, List.Mem.tail _ (List.Mem.head _)⟩
      obtain ⟨v, hv_mem⟩ := hpos_in
      have := hall_neg _ hv_mem
      simp at this
    · -- clause is in extension clauses
      rw [List.mem_flatten] at hc2s
      obtain ⟨extList, hextList_mem, hclause_in_ext⟩ := hc2s
      rw [List.mem_mapIdx] at hextList_mem
      obtain ⟨lIdx, _, hextList_eq⟩ := hextList_mem
      rw [← hextList_eq] at hclause_in_ext
      split_ifs at hclause_in_ext with _
      · simp only [List.mem_nil_iff] at hclause_in_ext
      all_goals
        simp only [List.mem_singleton] at hclause_in_ext
        rw [List.all_eq_true] at hall_neg
        have hpos_in : ∃ v, (v, true) ∈ clause := by
          rw [hclause_in_ext]; exact ⟨_, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩
        obtain ⟨v, hv_mem⟩ := hpos_in
        have := hall_neg _ hv_mem
        simp at this
  | inr hfinal =>
    rw [List.mem_flatten] at hfinal
    obtain ⟨innerList, hinnerList_mem, hclause_in_inner⟩ := hfinal
    rw [List.mem_mapIdx] at hinnerList_mem
    obtain ⟨kIdx', hkIdx'_bound, hinnerList_eq⟩ := hinnerList_mem
    simp only [hmd', ↓reduceDIte] at hinnerList_eq
    rw [← hinnerList_eq] at hclause_in_inner
    simp only [List.mem_singleton] at hclause_in_inner

    let k' := (reachabilityVertices n m' d')[kIdx']'hkIdx'_bound

    have hk'_mem : k' ∈ reachabilityVertices n m' d' := List.getElem_mem hkIdx'_bound
    have hk'_props : (m'.val < k'.val ∧ k' ≠ m') ∧ k' ≠ d' := by
      simp only [reachabilityVertices, List.mem_filter, List.mem_finRange, true_and,
                 Bool.and_eq_true, decide_eq_true_eq] at hk'_mem
      refine ⟨⟨hk'_mem.1.1, ?_⟩, hk'_mem.2⟩
      exact fun h => Nat.lt_irrefl m'.val (h ▸ hk'_mem.1.1)
    have hk'_gt_m' : m' < k' := hk'_props.1.1
    have hk'_ne_m' : k' ≠ m' := hk'_props.1.2
    have hk'_ne_d' : k' ≠ d' := hk'_props.2

    let edgeIJ := PropVar.edge m' d' hmd'
    let edgeJK : PropVar n :=
      if hjk : d' < k' then PropVar.edge d' k' hjk
      else if hkj : k' < d' then PropVar.edge k' d' hkj
      else PropVar.aux 0
    let auxPerIter := (reachabilityVertices n m' d').length
    let auxStart := auxStartForPair n g m' d'
    let reachedK : PropVar n := PropVar.aux (auxStart + (g - 4 - 1) * auxPerIter + kIdx')

    have hclause_eq : clause = [Literal.neg edgeIJ, Literal.neg edgeJK, Literal.neg reachedK] := by
      rw [hclause_in_inner]


    have hlit1_mem : Literal.neg edgeIJ ∈ clause := by rw [hclause_eq]; exact List.Mem.head _
    have hlit2_mem : Literal.neg edgeJK ∈ clause := by
      rw [hclause_eq]; exact List.Mem.tail _ (List.Mem.head _)
    have hlit3_mem : Literal.neg reachedK ∈ clause := by
      rw [hclause_eq]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))

    have hlit1_ne := h_none_sat _ hlit1_mem
    have hlit2_ne := h_none_sat _ hlit2_mem
    have hlit3_ne := h_none_sat _ hlit3_mem

    have hlit1_false : Literal.eval (semanticWitness n g σ_edge) (Literal.neg edgeIJ) = false :=
      Bool.eq_false_iff.mpr hlit1_ne
    have hlit2_false : Literal.eval (semanticWitness n g σ_edge) (Literal.neg edgeJK) = false :=
      Bool.eq_false_iff.mpr hlit2_ne
    have hlit3_false : Literal.eval (semanticWitness n g σ_edge) (Literal.neg reachedK) = false :=
      Bool.eq_false_iff.mpr hlit3_ne

    rw [neg_lit_eval_false_iff] at hlit1_false hlit2_false hlit3_false

    let G := (PropGraph.fromAssignment σ_edge).toSimpleGraph

    have hedge_md : σ_edge (.edge m' d' hmd') = true := by
      rw [← semanticWitness_edge σ_edge m' d' hmd']
      exact hlit1_false

    have hadj_md : G.Adj m' d' := by
      rw [PropGraph_adj_iff_edge]
      simp only [hmd', ↓reduceDIte]
      exact hedge_md

    have hadj_dk : G.Adj d' k' := by
      rw [PropGraph_adj_iff]
      simp only [PropGraph.fromAssignment]
      by_cases hjk : d' < k'
      · simp only [hjk, ↓reduceDIte]
        simp only [edgeJK, hjk, ↓reduceDIte] at hlit2_false
        rw [← semanticWitness_edge σ_edge d' k' hjk]
        exact hlit2_false
      · by_cases hkj : k' < d'
        · simp only [hjk, hkj, ↓reduceDIte]
          simp only [edgeJK, hjk, hkj, ↓reduceDIte] at hlit2_false
          rw [← semanticWitness_edge σ_edge k' d' hkj]
          exact hlit2_false
        · -- k' = d' contradicts hk'_ne_d'
          have heq : k' = d' := by
            apply Fin.ext
            have h1 : ¬(d'.val < k'.val) := hjk
            have h2 : ¬(k'.val < d'.val) := hkj
            omega
          exact absurd heq hk'_ne_d'

    have hreach : semanticReachable σ_edge m' d' k' (g - 4) = true := by
      have haux := semanticWitness_aux_correct σ_edge m' d' hmd' kIdx' (g - 4)
        hkIdx'_bound (by omega) (by omega) hg
      simp only at haux
      simp only [reachedK, auxStart, auxPerIter] at hlit3_false
      rw [haux] at hlit3_false
      exact hlit3_false

    have hm'_ne_d' : m' ≠ d' := Fin.ne_of_val_ne (Nat.ne_of_lt hmd')
    have hd'_ne_k' : d' ≠ k' := hk'_ne_d'.symm
    have hm'_ne_k' : m' ≠ k' := hk'_ne_m'.symm

    obtain ⟨w_mk, hw_mk_len, hw_mk_avoids⟩ := semanticReachable_avoids σ_edge m' d' k' (g - 4)
      hreach hm'_ne_d' hk'_ne_d'

    let path_mk : G.Walk m' k' := w_mk.bypass
    have hpath : path_mk.IsPath := SimpleGraph.Walk.bypass_isPath w_mk
    have hpath_len : path_mk.length ≤ w_mk.length := SimpleGraph.Walk.length_bypass_le w_mk

    have hd'_not_in_path : d' ∉ path_mk.support := by
      intro hd'_in
      exact hw_mk_avoids (SimpleGraph.Walk.support_bypass_subset w_mk hd'_in)

    have hm'_not_in_tail : m' ∉ path_mk.support.tail := by
      have hnd := hpath.support_nodup
      rw [SimpleGraph.Walk.support_eq_cons] at hnd
      exact (List.nodup_cons.mp hnd).1

    obtain ⟨w_cycle, hw_cycle_is_cycle, hw_cycle_len_eq⟩ := cycle_from_path_and_edges G m' d' k'
      path_mk hpath (G.symm hadj_dk) (G.symm hadj_md) hm'_ne_d' hm'_ne_k' hd'_ne_k'
      hd'_not_in_path hm'_not_in_tail

    have hw_cycle_len : w_cycle.length ≤ g - 1 := by
      rw [hw_cycle_len_eq]
      omega

    have hcycle_exists : ∃ v, ∃ w : G.Walk v v, w.IsCycle ∧ w.length ≤ w_cycle.length := by
      exact ⟨m', w_cycle, hw_cycle_is_cycle, le_refl _⟩
    obtain ⟨v, w_actual_cycle, hw_actual_is_cycle, hw_actual_len⟩ := hcycle_exists

    have hgirth_bound := hgirth v w_actual_cycle hw_actual_is_cycle

    omega

lemma semanticWitness_sat_all_clauses {n g : Nat} (σ_edge : Assignment n)
    (hgirth : Constraint.GirthAtLeast (PropGraph.fromAssignment σ_edge).toSimpleGraph g)
    (hg : g > 4) (clause : Clause (PropVar n))
    (hclause : clause ∈ encodeMinGirthCompact n g) :
    Clause.eval (semanticWitness n g σ_edge) clause = true := by
  rcases clause_has_pos_or_all_neg hg clause hclause with hpos | ⟨hall_neg, m, d, hmd, kIdx, hkIdx⟩
  · exact clause_with_pos_literal_sat σ_edge hg clause hclause hpos
  · exact final_clause_satisfied σ_edge hgirth hg clause hall_neg hclause

/-! ## Main Completeness Theorem -/

theorem encodeMinGirthCompact_complete {n g : Nat} (σ_edge : Assignment n)
    (hgirth : Constraint.GirthAtLeast (PropGraph.fromAssignment σ_edge).toSimpleGraph g) :
    ∃ σ : Assignment n, Assignment.agreeOnEdges σ σ_edge ∧
      CNF.eval σ (encodeMinGirthCompact n g) = true := by
  by_cases hg : g ≤ 3
  · -- Case g ≤ 3: encoding is empty
    use σ_edge
    constructor
    · intro i j h; rfl
    · unfold encodeMinGirthCompact encodeMinGirthCompactAux
      simp only [hg, ↓reduceIte, CNF.eval, List.all_nil]
  · -- Case g > 3
    push_neg at hg
    have hgirth4 : Constraint.GirthAtLeast (PropGraph.fromAssignment σ_edge).toSimpleGraph 4 := by
      intro v w hw; exact Nat.le_trans hg (hgirth v w hw)
    by_cases hg4 : g = 4
    · -- Case g = 4: use witnessAssignment (no aux vars)
      subst hg4
      use witnessAssignment σ_edge
      exact ⟨witnessAssignment_Assignment.agreeOnEdges σ_edge, g4_witnessAssignment_sat σ_edge hgirth4⟩
    · -- Case g > 4: use semantic witness
      have hg_gt_4 : g > 4 := Nat.lt_of_le_of_ne hg (fun h => hg4 h.symm)
      use semanticWitness n g σ_edge
      constructor
      · exact semanticWitness_Assignment.agreeOnEdges n g σ_edge
      · rw [CNF.eval, List.all_eq_true]
        intro clause hclause
        exact semanticWitness_sat_all_clauses σ_edge hgirth hg_gt_4 clause hclause

/-- Compact encoding is satisfiable iff basic encoding is satisfiable.
    Both encode the property: GirthAtLeast g -/
theorem encodeMinGirthCompact_equiv_satisfiable {n g : Nat} :
    (∃ σ, CNF.eval σ (encodeMinGirthCompact n g) = true) ↔
    (∃ σ, CNF.eval σ (encodeMinGirth n g) = true) := by
  constructor
  · -- compact satisfiable → basic satisfiable
    intro ⟨σ, hcompact⟩
    have hgirth := encodeMinGirthCompact_sound σ hcompact
    use σ
    exact encodeMinGirth_complete σ hgirth
  · -- basic satisfiable → compact satisfiable
    intro ⟨σ_edge, hbasic⟩
    have hgirth := encodeMinGirth_sound σ_edge hbasic
    obtain ⟨σ, _, hsat⟩ := encodeMinGirthCompact_complete σ_edge hgirth
    exact ⟨σ, hsat⟩

end LeanSMS.Encode
