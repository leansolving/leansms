/-
  LeanSMS - CliqueFree k Encoding Correctness Proofs
  Generalized soundness and completeness for arbitrary k
-/

import LeanSMS.Encode.CliqueFree
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.List.Sort

namespace LeanSMS.Encode

open LeanSMS

/-! ## Helper lemmas about the cliques function -/

/-- finRange n produces a sorted list -/
lemma finRange_sorted (n : Nat) : (List.finRange n).Sorted (· < ·) := by
  unfold List.finRange List.Sorted
  rw [List.pairwise_ofFn]
  intro i j hij
  exact hij

/-- If acc is sorted in descending order, acc.reverse is sorted in ascending order -/
lemma sorted_reverse_of_sorted_gt {n : Nat} {acc : List (Fin n)}
    (h : acc.Sorted (· > ·)) : acc.reverse.Sorted (· < ·) := by
  unfold List.Sorted at h ⊢
  rw [List.pairwise_reverse]
  convert h using 2

/-- Helper: cliques.go n maintains sorted property -/
lemma cliques_go_sorted {n : Nat} (k : Nat) (remaining : List (Fin n)) (acc : List (Fin n))
    (hacc : acc.Sorted (· > ·)) (hrem : remaining.Sorted (· < ·))
    (hbound : ∀ a ∈ acc, ∀ r ∈ remaining, a < r) :
    ∀ vs ∈ cliques.go n k remaining acc, vs.Sorted (· < ·) := by
  induction k, remaining, acc using cliques.go.induct n with
  | case1 _ acc =>
    intro vs hvs
    simp only [cliques.go, List.mem_singleton] at hvs
    rw [hvs]
    exact sorted_reverse_of_sorted_gt hacc
  | case2 _ acc =>
    intro vs hvs
    simp only [cliques.go, List.not_mem_nil] at hvs
  | case3 k v rest acc ih1 ih2 =>
    intro vs hvs
    simp only [cliques.go, List.mem_append] at hvs
    cases hvs with
    | inl hvs_left =>
      apply ih1 _ _ _ vs hvs_left
      · apply List.Pairwise.cons
        · intro a ha
          exact hbound a ha v (by simp)
        · exact hacc
      · exact List.Pairwise.of_cons hrem
      · intro a ha r hr
        simp only [List.mem_cons] at ha
        cases ha with
        | inl ha_eq =>
          rw [ha_eq]
          exact List.rel_of_pairwise_cons hrem hr
        | inr ha_acc =>
          have hr' : r ∈ v :: rest := List.mem_cons_of_mem v hr
          exact hbound a ha_acc r hr'
    | inr hvs_right =>
      apply ih2 hacc _ _ vs hvs_right
      · exact List.Pairwise.of_cons hrem
      · intro a ha r hr
        have hr' : r ∈ v :: rest := List.mem_cons_of_mem v hr
        exact hbound a ha r hr'

/-- All lists in cliques n k are sorted -/
lemma cliques_sorted {n k : Nat} {vs : List (Fin n)} (hvs : vs ∈ cliques n k) :
    vs.Sorted (· < ·) := by
  unfold cliques at hvs
  apply cliques_go_sorted k (List.finRange n) [] _ _ _ vs hvs
  · exact List.Pairwise.nil
  · exact finRange_sorted n
  · intro a ha; simp at ha

/-- Helper for proving length of cliques.go results -/
lemma cliques_go_length {n : Nat} (k : Nat) (remaining : List (Fin n)) (acc : List (Fin n)) :
    ∀ vs ∈ cliques.go n k remaining acc, vs.length = k + acc.length := by
  induction k, remaining, acc using cliques.go.induct n with
  | case1 _ acc =>
    intro vs hvs
    simp only [cliques.go, List.mem_singleton] at hvs
    rw [hvs]
    simp only [Nat.zero_add, List.length_reverse]
  | case2 _ acc =>
    intro vs hvs
    simp only [cliques.go, List.not_mem_nil] at hvs
  | case3 k v rest acc ih1 ih2 =>
    intro vs hvs
    simp only [cliques.go, List.mem_append] at hvs
    cases hvs with
    | inl hvs_left =>
      have := ih1 vs hvs_left
      simp only [List.length_cons] at this
      omega
    | inr hvs_right =>
      have := ih2 vs hvs_right
      omega

/-- All lists in cliques n k have length k -/
lemma cliques_length {n k : Nat} {vs : List (Fin n)} (hvs : vs ∈ cliques n k) :
    vs.length = k := by
  unfold cliques at hvs
  have := cliques_go_length k (List.finRange n) [] vs hvs
  simp at this
  exact this

/-- All lists in cliques n k have no duplicates -/
lemma cliques_nodup {n k : Nat} {vs : List (Fin n)} (hvs : vs ∈ cliques n k) :
    vs.Nodup := by
  have hsorted := cliques_sorted hvs
  exact List.Sorted.nodup hsorted

/-! ## Membership lemma for sorted lists in cliques -/

/-- Helper: if vs is sorted and contained in remaining, then acc.reverse ++ vs is in cliques.go -/
lemma mem_cliques_go_of_sorted {n : Nat} (k : Nat) (remaining acc : List (Fin n))
    (hrem_sorted : remaining.Sorted (· < ·)) :
    ∀ vs : List (Fin n), vs.Sorted (· < ·) → vs.length = k → (∀ v ∈ vs, v ∈ remaining) →
    (∀ a ∈ acc, ∀ v ∈ vs, a < v) →
    acc.reverse ++ vs ∈ cliques.go n k remaining acc := by
  induction k, remaining, acc using cliques.go.induct n with
  | case1 t acc =>
    intro vs hvs_sorted hvs_len hvs_sub hacc_lt_vs
    simp only [List.length_eq_zero_iff] at hvs_len
    subst hvs_len
    simp [cliques.go]
  | case2 k' acc =>
    intro vs hvs_sorted hvs_len hvs_sub hacc_lt_vs
    -- vs.length = k' + 1 > 0 but vs ⊆ [], contradiction
    cases vs with
    | nil => simp at hvs_len
    | cons v vs' =>
      have := hvs_sub v (by simp)
      simp at this
  | case3 k' r rs acc ih1 ih2 =>
    intro vs hvs_sorted hvs_len hvs_sub hacc_lt_vs
    simp only [cliques.go, List.mem_append]
    -- Decide whether r ∈ vs
    by_cases hr_in_vs : r ∈ vs
    · -- r is in vs, and since both are sorted with r = min(remaining), r is the head of vs
      left
      cases vs with
      | nil => simp at hr_in_vs
      | cons v rest =>
        -- Need to show v = r
        have hv_mem : v ∈ r :: rs := hvs_sub v (by simp)
        simp only [List.mem_cons] at hv_mem
        cases hv_mem with
        | inl hv_eq_r =>
          -- v = r, so vs = r :: rest
          subst hv_eq_r
          -- Apply IH1 with rest
          have hrest_sorted : rest.Sorted (· < ·) := List.Pairwise.of_cons hvs_sorted
          have hrest_len : rest.length = k' := by simp at hvs_len; exact hvs_len
          have hrest_sub : ∀ x ∈ rest, x ∈ rs := by
            intro x hx
            have hxmem : x ∈ v :: rest := List.mem_cons_of_mem v hx
            have : x ∈ v :: rs := hvs_sub x hxmem
            simp only [List.mem_cons] at this
            cases this with
            | inl hx_eq_v =>
              have hv_lt_x : v < x := List.rel_of_pairwise_cons hvs_sorted hx
              rw [hx_eq_v] at hv_lt_x
              exact (Nat.lt_irrefl v hv_lt_x).elim
            | inr hx_in_rs => exact hx_in_rs
          have hacc'_lt_rest : ∀ a' ∈ v :: acc, ∀ x ∈ rest, a' < x := by
            intro a' ha' x hx
            simp only [List.mem_cons] at ha'
            cases ha' with
            | inl ha'_eq_v =>
              rw [ha'_eq_v]
              exact List.rel_of_pairwise_cons hvs_sorted hx
            | inr ha'_in_acc =>
              exact hacc_lt_vs a' ha'_in_acc x (List.mem_cons_of_mem v hx)
          have hih := ih1 (List.Pairwise.of_cons hrem_sorted) rest hrest_sorted hrest_len hrest_sub hacc'_lt_rest
          simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hih
          exact hih
        | inr hv_in_rs =>
          -- v ∈ rs, so v > r (since r :: rs is sorted)
          have hr_lt_v : r < v := List.rel_of_pairwise_cons hrem_sorted hv_in_rs
          -- But r ∈ vs and vs = v :: rest is sorted, so either r = v or r > v
          simp only [List.mem_cons] at hr_in_vs
          cases hr_in_vs with
          | inl hr_eq_v =>
            rw [hr_eq_v] at hr_lt_v
            exact (Nat.lt_irrefl v hr_lt_v).elim
          | inr hr_in_rest =>
            have hv_lt_r : v < r := List.rel_of_pairwise_cons hvs_sorted hr_in_rest
            exact (Nat.lt_asymm hr_lt_v hv_lt_r).elim
    · -- r ∉ vs, so vs ⊆ rs
      right
      have hvs_sub_rs : ∀ x ∈ vs, x ∈ rs := by
        intro x hx
        have : x ∈ r :: rs := hvs_sub x hx
        simp only [List.mem_cons] at this
        cases this with
        | inl hx_eq_r => exact (hr_in_vs (hx_eq_r ▸ hx)).elim
        | inr hx_in_rs => exact hx_in_rs
      exact ih2 (List.Pairwise.of_cons hrem_sorted) vs hvs_sorted hvs_len hvs_sub_rs hacc_lt_vs

/-- Any sorted k-element list from Fin n is in cliques n k -/
lemma mem_cliques_of_sorted {n k : Nat} {vs : List (Fin n)}
    (hsorted : vs.Sorted (· < ·)) (hlen : vs.length = k) :
    vs ∈ cliques n k := by
  unfold cliques
  have := mem_cliques_go_of_sorted k (List.finRange n) [] (finRange_sorted n)
    vs hsorted hlen (fun v _ => List.mem_finRange v) (by simp)
  simp at this
  exact this

/-! ## Clause satisfaction lemmas -/

/-- Key helper: if clause not satisfied, all edges among vs are true -/
lemma clause_not_sat_implies_edges_true {n : Nat} {σ : Assignment n} {vs : List (Fin n)}
    (hsorted : vs.Sorted (· < ·))
    (hnotsat : Clause.eval σ (forbidCliqueClause vs) = false) :
    ∀ (i j : Fin n) (hij : i < j), i ∈ vs → j ∈ vs → σ (.edge i j hij) = true := by
  intro i j hij hi hj
  by_contra hfalse
  simp only [Bool.not_eq_true] at hfalse
  unfold forbidCliqueClause at hnotsat
  simp only [Clause.eval] at hnotsat
  rw [List.any_eq_false] at hnotsat
  -- We prove that (i, j) is in cliqueEdges vs, so its negated literal is in the clause
  -- and evaluates to true (contradicting hnotsat)
  -- Get the indices
  have hi_mem := List.mem_iff_getElem.mp hi
  have hj_mem := List.mem_iff_getElem.mp hj
  obtain ⟨idx_i, hidx_i, hi_eq⟩ := hi_mem
  obtain ⟨idx_j, hidx_j, hj_eq⟩ := hj_mem
  -- Since vs is sorted and i < j, idx_i < idx_j
  have hidx_lt : idx_i < idx_j := by
    by_contra hge
    push_neg at hge
    rcases Nat.lt_or_eq_of_le hge with hgt | heq
    · -- idx_j < idx_i
      have hji : vs[idx_j] < vs[idx_i] := by
        have := List.Sorted.rel_get_of_lt hsorted (by exact hgt : ⟨idx_j, hidx_j⟩ < ⟨idx_i, hidx_i⟩)
        simp only [List.get_eq_getElem] at this
        exact this
      rw [hi_eq, hj_eq] at hji
      exact Nat.lt_asymm hij hji
    · -- idx_i = idx_j
      subst heq
      rw [hi_eq] at hj_eq
      exact Nat.lt_irrefl j (hj_eq ▸ hij)
  -- Now (i, j) is in cliqueEdges - we show this constructively
  -- (i, j) appears in the edges generated for index idx_i
  have hmem_edges : (i, j) ∈ cliqueEdges vs := by
    unfold cliqueEdges
    simp only [List.mem_flatten, List.mem_mapIdx]
    use (vs.drop (idx_i + 1)).filterMap fun w =>
          if vs[idx_i]'hidx_i < w then some (vs[idx_i]'hidx_i, w)
          else if w < vs[idx_i]'hidx_i then some (w, vs[idx_i]'hidx_i) else none
    refine ⟨⟨idx_i, hidx_i, rfl⟩, ?_⟩
    simp only [List.mem_filterMap]
    use j
    constructor
    · -- j ∈ vs.drop (idx_i + 1)
      have hlen : idx_j - (idx_i + 1) < (vs.drop (idx_i + 1)).length := by
        rw [List.length_drop]
        omega
      have heq : vs[idx_j] = (vs.drop (idx_i + 1))[idx_j - (idx_i + 1)]'hlen := by
        rw [List.getElem_drop]
        congr
        omega
      have hmem : (vs.drop (idx_i + 1))[idx_j - (idx_i + 1)]'hlen ∈ vs.drop (idx_i + 1) :=
        List.getElem_mem hlen
      rw [← hj_eq, heq]
      exact hmem
    · rw [hi_eq]
      simp only [hij, ↓reduceIte]
  -- The literal ¬e_{i,j} is in the clause
  have hlit_mem : Literal.neg (PropVar.edge i j hij) ∈ (cliqueEdges vs).filterMap fun (a, b) =>
      if h : a < b then some (Literal.neg (PropVar.edge a b h)) else none := by
    simp only [List.mem_filterMap]
    use (i, j)
    constructor
    · exact hmem_edges
    · simp only [hij, ↓reduceDIte]
  -- Apply hnotsat to this literal
  have := hnotsat (Literal.neg (PropVar.edge i j hij)) hlit_mem
  simp only [Literal.eval, Literal.neg] at this
  rw [hfalse] at this
  simp at this

/-! ## Key lemma: sorted lists with all edges form cliques -/

/-- Convert edge truth to adjacency in PropGraph -/
lemma PropGraph_adj_of_edge_true {n : Nat} (σ : Assignment n) {i j : Fin n} (hij : i < j)
    (htrue : σ (.edge i j hij) = true) :
    (PropGraph.fromAssignment σ).toSimpleGraph.Adj i j := by
  show (PropGraph.fromAssignment σ).edge i j = true
  simp only [PropGraph.fromAssignment, hij, ↓reduceDIte]
  exact htrue

/-- If all edges among k sorted vertices are present, they form a k-clique embedding -/
lemma sorted_vertices_form_clique {n k : Nat} {σ : Assignment n} {vs : List (Fin n)}
    (hsorted : vs.Sorted (· < ·)) (hlen : vs.length = k)
    (hedges : ∀ (i j : Fin n) (hij : i < j), i ∈ vs → j ∈ vs → σ (.edge i j hij) = true) :
    ∃ (f : Fin k → Fin n), Function.Injective f ∧
      (∀ a b : Fin k, a ≠ b →
        (PropGraph.fromAssignment σ).toSimpleGraph.Adj (f a) (f b)) := by
  have hf : ∀ i : Fin k, i.val < vs.length := by intro i; rw [hlen]; exact i.isLt
  let f : Fin k → Fin n := fun i => vs[i.val]'(hf i)
  use f
  constructor
  · -- Injective
    intro a b hab
    by_contra hne
    have hlt_or_gt : a.val < b.val ∨ b.val < a.val := Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
    cases hlt_or_gt with
    | inl halt =>
      have hrel := List.Sorted.rel_get_of_lt hsorted (by exact halt : (⟨a.val, hf a⟩ : Fin vs.length) < ⟨b.val, hf b⟩)
      simp only [List.get_eq_getElem] at hrel
      have hne' : vs[a.val] ≠ vs[b.val] := Fin.ne_of_lt hrel
      exact hne' hab
    | inr hblt =>
      have hrel := List.Sorted.rel_get_of_lt hsorted (by exact hblt : (⟨b.val, hf b⟩ : Fin vs.length) < ⟨a.val, hf a⟩)
      simp only [List.get_eq_getElem] at hrel
      have hne' : vs[b.val] ≠ vs[a.val] := Fin.ne_of_lt hrel
      exact hne' hab.symm
  · -- Pairwise adjacent
    intro a b hne
    have ha := List.getElem_mem (hf a)
    have hb := List.getElem_mem (hf b)
    have hlt_or_gt : a.val < b.val ∨ b.val < a.val := Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
    cases hlt_or_gt with
    | inl halt =>
      have hflt : f a < f b := List.Sorted.rel_get_of_lt hsorted (by exact halt : (⟨a.val, hf a⟩ : Fin vs.length) < ⟨b.val, hf b⟩)
      have htrue := hedges (f a) (f b) hflt ha hb
      exact PropGraph_adj_of_edge_true σ hflt htrue
    | inr hblt =>
      have hflt : f b < f a := List.Sorted.rel_get_of_lt hsorted (by exact hblt : (⟨b.val, hf b⟩ : Fin vs.length) < ⟨a.val, hf a⟩)
      have htrue := hedges (f b) (f a) hflt hb ha
      exact (PropGraph_adj_of_edge_true σ hflt htrue).symm

/-! ## Main theorems -/

/-- Completeness: If graph is CliqueFree k, CNF is satisfied -/
theorem encodeCliqueFree_complete {n k : Nat} (σ : Assignment n)
    (hfree : (PropGraph.fromAssignment σ).toSimpleGraph.CliqueFree k) :
    CNF.eval σ (encodeCliqueFree n k) = true := by
  unfold CNF.eval encodeCliqueFree
  rw [List.all_eq_true]
  intro clause hmem
  simp only [List.mem_map] at hmem
  obtain ⟨vs, hvs_mem, hvs_eq⟩ := hmem
  rw [← hvs_eq]
  have hsorted := cliques_sorted hvs_mem
  have hlen := cliques_length hvs_mem
  by_contra hnotsat
  simp only [Bool.not_eq_true] at hnotsat
  -- If clause not satisfied, all edges among vs are true
  have hedge_true := clause_not_sat_implies_edges_true hsorted hnotsat
  -- Build a k-clique embedding, contradicting hfree
  rw [SimpleGraph.cliqueFree_iff] at hfree
  rw [isEmpty_iff] at hfree
  apply hfree
  have hex := sorted_vertices_form_clique hsorted hlen hedge_true
  let f := Classical.choose hex
  have hspec := Classical.choose_spec hex
  have hinj : Function.Injective f := hspec.1
  have hadj : ∀ a b : Fin k, a ≠ b → (PropGraph.fromAssignment σ).toSimpleGraph.Adj (f a) (f b) := hspec.2
  -- Build the embedding with map_rel_iff
  have hmap_adj_iff : ∀ a b : Fin k, (PropGraph.fromAssignment σ).toSimpleGraph.Adj (f a) (f b) ↔
      (SimpleGraph.completeGraph (Fin k)).Adj a b := by
    intro a b
    simp only [SimpleGraph.completeGraph_eq_top, SimpleGraph.top_adj]
    constructor
    · intro hadj_ab heq
      -- G.Adj is irreflexive, so f a ≠ f b, hence a ≠ b by injectivity
      rw [heq] at hadj_ab
      exact (PropGraph.fromAssignment σ).toSimpleGraph.loopless (f b) hadj_ab
    · exact hadj a b
  exact ⟨⟨f, hinj⟩, @hmap_adj_iff⟩

/-- Soundness: If CNF satisfied, graph is CliqueFree k -/
theorem encodeCliqueFree_sound {n k : Nat} (σ : Assignment n)
    (hsat : CNF.eval σ (encodeCliqueFree n k) = true) :
    (PropGraph.fromAssignment σ).toSimpleGraph.CliqueFree k := by
  rw [SimpleGraph.cliqueFree_iff]
  by_contra h
  rw [not_isEmpty_iff] at h
  obtain ⟨f⟩ := h
  -- f : completeGraph (Fin k) ↪g G
  let G := (PropGraph.fromAssignment σ).toSimpleGraph
  -- Sort the vertices
  let vertices : List (Fin n) := (List.finRange k).map f
  let sorted_vertices := vertices.insertionSort (· ≤ ·)
  have hlen_sorted : sorted_vertices.length = k := by
    simp only [sorted_vertices, List.length_insertionSort, vertices, List.length_map, List.length_finRange]
  have hnodup_vertices : vertices.Nodup := by
    simp only [vertices, List.nodup_map_iff_inj_on, List.nodup_finRange]
    intro a _ b _ hab
    exact f.injective hab
  have hnodup_sorted : sorted_vertices.Nodup := by
    exact List.Perm.nodup (List.perm_insertionSort (· ≤ ·) vertices).symm hnodup_vertices
  have hsorted_le : sorted_vertices.Sorted (· ≤ ·) := List.sorted_insertionSort (· ≤ ·) vertices
  have hsorted_lt : sorted_vertices.Sorted (· < ·) := by
    -- Use that sorted + nodup implies strict sorted
    have : ∀ (xs : List (Fin n)), xs.Sorted (· ≤ ·) → xs.Nodup → xs.Sorted (· < ·) := by
      intro xs
      induction xs with
      | nil => intro _ _; exact List.Pairwise.nil
      | cons x ys ih =>
        intro hle hnodup
        apply List.Pairwise.cons
        · intro y hy
          have hle_y := List.rel_of_pairwise_cons hle hy
          have hne : x ≠ y := by
            intro heq
            rw [heq] at hnodup
            exact List.not_nodup_cons_of_mem hy hnodup
          exact Nat.lt_of_le_of_ne hle_y (fun h => hne (Fin.ext h))
        · exact ih (List.Pairwise.of_cons hle) (List.Nodup.of_cons hnodup)
    exact this sorted_vertices hsorted_le hnodup_sorted
  -- sorted_vertices ∈ cliques n k
  have hvs_in_cliques : sorted_vertices ∈ cliques n k := mem_cliques_of_sorted hsorted_lt hlen_sorted
  -- The clause for sorted_vertices is in the CNF
  have hclause_mem : forbidCliqueClause sorted_vertices ∈ (encodeCliqueFree n k) := by
    unfold encodeCliqueFree
    simp only [List.mem_map]
    use sorted_vertices
  -- CNF is satisfied, so clause is satisfied
  unfold CNF.eval at hsat
  have hclause_sat := List.all_eq_true.mp hsat (forbidCliqueClause sorted_vertices) hclause_mem
  -- But all edges among sorted_vertices are present (they're pairwise adjacent)
  have hedge_true : ∀ (i j : Fin n) (hij : i < j), i ∈ sorted_vertices → j ∈ sorted_vertices →
      σ (.edge i j hij) = true := by
    intro i j hij hi hj
    have hperm := List.perm_insertionSort (· ≤ ·) vertices
    have hi_vert : i ∈ vertices := hperm.mem_iff.mp hi
    have hj_vert : j ∈ vertices := hperm.mem_iff.mp hj
    simp only [vertices, List.mem_map, List.mem_finRange, true_and] at hi_vert hj_vert
    obtain ⟨a, ha⟩ := hi_vert
    obtain ⟨b, hb⟩ := hj_vert
    have hne : a ≠ b := by
      intro heq
      rw [heq, hb] at ha
      exact (Nat.lt_irrefl j) (ha ▸ hij)
    have hadj : G.Adj (f a) (f b) := f.map_adj_iff.mpr (by
      simp only [SimpleGraph.completeGraph_eq_top, SimpleGraph.top_adj]
      exact hne)
    simp only [G, PropGraph.toSimpleGraph] at hadj
    simp only [PropGraph.fromAssignment] at hadj
    split_ifs at hadj with hab_lt hab_gt
    · -- f a < f b
      have heq : PropVar.edge i j hij = PropVar.edge (f a) (f b) hab_lt := by
        subst ha hb
        rfl
      rw [heq]
      exact hadj
    · -- f b < f a, but we have i < j with f a = i and f b = j
      subst ha hb
      exact (Nat.lt_asymm hij hab_gt).elim
  have hnotsat : Clause.eval σ (forbidCliqueClause sorted_vertices) = false := by
    unfold forbidCliqueClause Clause.eval
    rw [List.any_eq_false]
    intro lit hlit
    simp only [List.mem_filterMap] at hlit
    obtain ⟨⟨i, j⟩, hmem, hlit_eq⟩ := hlit
    split_ifs at hlit_eq with hij
    · simp only [Option.some.injEq] at hlit_eq
      rw [← hlit_eq]
      simp only [Literal.eval, Literal.neg]
      unfold cliqueEdges at hmem
      simp only [List.mem_flatten, List.mem_mapIdx] at hmem
      obtain ⟨edges, ⟨idx, hidx, hedges⟩, hij_mem⟩ := hmem
      rw [← hedges] at hij_mem
      simp only [List.mem_filterMap] at hij_mem
      obtain ⟨w, hw_drop, hw_pair⟩ := hij_mem
      split_ifs at hw_pair with hvw hwv
      · simp only [Option.some.injEq, Prod.mk.injEq] at hw_pair
        have hi : i = sorted_vertices[idx] := hw_pair.1.symm
        have hj : j = w := hw_pair.2.symm
        have hi_mem : i ∈ sorted_vertices := hi ▸ List.getElem_mem hidx
        have hj_mem : j ∈ sorted_vertices := hj ▸ List.mem_of_mem_drop hw_drop
        have htrue := hedge_true i j hij hi_mem hj_mem
        simp [htrue]
      · simp only [Option.some.injEq, Prod.mk.injEq] at hw_pair
        have hi : i = w := hw_pair.1.symm
        have hj : j = sorted_vertices[idx] := hw_pair.2.symm
        have hi_mem : i ∈ sorted_vertices := hi ▸ List.mem_of_mem_drop hw_drop
        have hj_mem : j ∈ sorted_vertices := hj ▸ List.getElem_mem hidx
        have htrue := hedge_true i j hij hi_mem hj_mem
        simp [htrue]
  rw [hnotsat] at hclause_sat
  exact Bool.false_ne_true hclause_sat

/-- Correctness: CNF satisfied ↔ CliqueFree k -/
theorem encodeCliqueFree_correct {n k : Nat} (σ : Assignment n) :
    CNF.eval σ (encodeCliqueFree n k) = true ↔
    (PropGraph.fromAssignment σ).toSimpleGraph.CliqueFree k :=
  ⟨encodeCliqueFree_sound σ, encodeCliqueFree_complete σ⟩

end LeanSMS.Encode
