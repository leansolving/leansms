/-
  LeanSMS - Girth Constraint Encoding
  Encodes minimum girth constraints (no short cycles)

  Reference implementation: pysms/graph_builder.py
  - ckFree: forbid k-cycles
  - minGirth: forbid all cycles of length < k (basic)
  - minGirthCompact: compact distance-based encoding

  Girth of a graph is the length of its shortest cycle.
  Girth ≥ g means no cycles of length 3, 4, ..., g-1.
-/

import LeanSMS.Core.CNF
import LeanSMS.Core.Constraint

namespace LeanSMS.Encode

open LeanSMS

/-! ## Cycle Generation

For ckFree encoding, we need to generate all k-cycles in canonical form.
A k-cycle is a sequence of k distinct vertices forming a cycle.

Canonical form (to avoid duplicates):
1. The smallest vertex is first: cycle[0] = min(cycle)
2. Direction is canonical: cycle[1] < cycle[k-1]

This ensures each cycle is counted exactly once.
-/

/-- Generate all k-permutations of vertices 0..n-1.
    This is a helper that generates ordered selections of k distinct vertices. -/
def kPermutations (n k : Nat) : List (List (Fin n)) :=
  go k (List.finRange n) []
where
  go : Nat → List (Fin n) → List (Fin n) → List (List (Fin n))
  | 0, _, acc => [acc.reverse]
  | _, [], _ => []
  | k+1, v::vs, acc =>
    -- Include v in permutation
    let withV := go k vs (v::acc)
    -- Don't include v (but can still use remaining vertices)
    let withoutV := go (k+1) vs acc
    withV ++ withoutV

/-- Helper function for orderedKPermutations.
    Generates k-permutations from the available list. -/
def orderedKPermutationsAux {n : Nat} : Nat → List (Fin n) → List (List (Fin n))
  | 0, _ => [[]]
  | k+1, available =>
    available.flatMap fun v =>
      let remaining := available.filter (· ≠ v)
      (orderedKPermutationsAux k remaining).map (v :: ·)

/-- Generate all k-permutations where order matters (true permutations).
    For cycles, we need ordered sequences, not combinations. -/
def orderedKPermutations (n k : Nat) : List (List (Fin n)) :=
  if k > n then []
  else orderedKPermutationsAux k (List.finRange n)

/-! ## Properties of orderedKPermutationsAux -/

/-- Elements of lists produced by orderedKPermutationsAux come from the available list -/
lemma orderedKPermutationsAux_mem {n : Nat} :
    ∀ (k : Nat) (available : List (Fin n)) (l : List (Fin n)),
    l ∈ orderedKPermutationsAux k available → ∀ x ∈ l, x ∈ available := by
  intro k
  induction k with
  | zero =>
    intro available l hl x hx
    simp only [orderedKPermutationsAux, List.mem_singleton] at hl
    subst hl
    simp at hx
  | succ k ih =>
    intro available l hl x hx
    simp only [orderedKPermutationsAux, List.mem_flatMap, List.mem_map] at hl
    obtain ⟨v, hv_avail, rest, hrest_mem, rfl⟩ := hl
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hv_avail
    · have := ih (available.filter (· ≠ v)) rest hrest_mem x hx
      exact List.mem_of_mem_filter this

/-- Lists produced by orderedKPermutationsAux have length k -/
lemma orderedKPermutationsAux_length {n : Nat} :
    ∀ (k : Nat) (available : List (Fin n)) (l : List (Fin n)),
    l ∈ orderedKPermutationsAux k available → l.length = k := by
  intro k
  induction k with
  | zero =>
    intro available l hl
    simp only [orderedKPermutationsAux, List.mem_singleton] at hl
    subst hl
    rfl
  | succ k ih =>
    intro available l hl
    simp only [orderedKPermutationsAux, List.mem_flatMap, List.mem_map] at hl
    obtain ⟨v, _, rest, hrest_mem, rfl⟩ := hl
    simp only [List.length_cons]
    rw [ih (available.filter (· ≠ v)) rest hrest_mem]

/-- Lists produced by orderedKPermutationsAux have no duplicates when available has no duplicates -/
lemma orderedKPermutationsAux_nodup {n : Nat} :
    ∀ (k : Nat) (available : List (Fin n)) (havail : available.Nodup) (l : List (Fin n)),
    l ∈ orderedKPermutationsAux k available → l.Nodup := by
  intro k
  induction k with
  | zero =>
    intro available _ l hl
    simp only [orderedKPermutationsAux, List.mem_singleton] at hl
    subst hl
    exact List.nodup_nil
  | succ k ih =>
    intro available havail l hl
    simp only [orderedKPermutationsAux, List.mem_flatMap, List.mem_map] at hl
    obtain ⟨v, _, rest, hrest_mem, rfl⟩ := hl
    rw [List.nodup_cons]
    constructor
    · intro hv_in_rest
      have hv_filter := orderedKPermutationsAux_mem k (available.filter (· ≠ v)) rest hrest_mem v hv_in_rest
      simp only [List.mem_filter, ne_eq, decide_eq_true_eq] at hv_filter
      exact hv_filter.2 trivial
    · have hfilter_nodup : (available.filter (· ≠ v)).Nodup := List.Nodup.filter _ havail
      exact ih (available.filter (· ≠ v)) hfilter_nodup rest hrest_mem

/-- Lists in orderedKPermutations have length k -/
lemma orderedKPermutations_length {n k : Nat} {l : List (Fin n)}
    (hl : l ∈ orderedKPermutations n k) : l.length = k := by
  unfold orderedKPermutations at hl
  split_ifs at hl with hkn
  · simp at hl
  · exact orderedKPermutationsAux_length k (List.finRange n) l hl

/-- Lists in orderedKPermutations have no duplicates -/
lemma orderedKPermutations_nodup {n k : Nat} {l : List (Fin n)}
    (hl : l ∈ orderedKPermutations n k) : l.Nodup := by
  unfold orderedKPermutations at hl
  split_ifs at hl with hkn
  · simp at hl
  · exact orderedKPermutationsAux_nodup k (List.finRange n) (List.nodup_finRange n) l hl

/-- Check if a cycle is in canonical form:
    1. First vertex is minimum
    2. Second vertex < last vertex (direction canonical) -/
def isCanonicalCycle (cycle : List (Fin n)) : Bool :=
  match cycle with
  | [] => false
  | [_] => false
  | first :: rest =>
    -- Check first is minimum
    let isFirstMin := rest.all (first ≤ ·)
    -- Check direction: second < last
    let second := rest.head?
    let last := rest.getLast?
    match second, last with
    | some s, some l => isFirstMin && (s < l)
    | _, _ => false

/-- Generate all canonical k-cycles.
    A cycle (v₀, v₁, ..., v_{k-1}) represents edges:
    v₀-v₁, v₁-v₂, ..., v_{k-2}-v_{k-1}, v_{k-1}-v₀ -/
def canonicalCycles (n k : Nat) : List (List (Fin n)) :=
  (orderedKPermutations n k).filter isCanonicalCycle

/-! ## ckFree Encoding

Forbid k-cycles: for each potential k-cycle, at least one edge must be absent.

For cycle (v₀, v₁, ..., v_{k-1}):
  clause: ¬edge(v₀,v₁) ∨ ¬edge(v₁,v₂) ∨ ... ∨ ¬edge(v_{k-1},v₀)
-/

/-- Get edges of a cycle as pairs (with i < j normalization).
    For cycle [v₀, v₁, ..., v_{k-1}], returns:
    (v₀,v₁), (v₁,v₂), ..., (v_{k-2},v_{k-1}), (v_{k-1},v₀) -/
def cycleEdges (cycle : List (Fin n)) : List (Fin n × Fin n) :=
  match cycle with
  | [] => []
  | [_] => []
  | first :: rest =>
    -- Edges along the path
    let pathEdges := (first :: rest).zip rest
    -- Closing edge from last back to first
    let last := rest.getLast?.getD first
    let closingEdge := (last, first)
    pathEdges ++ [closingEdge]

/-- Normalize edge to (min, max) form for PropVar.edge -/
def normalizeEdge (e : Fin n × Fin n) : Fin n × Fin n :=
  if e.1.val < e.2.val then e else (e.2, e.1)

/-- Forbid a single k-cycle: at least one edge must be absent.
    Creates a clause with negative literals for all cycle edges. -/
def forbidCycleClause (cycle : List (Fin n)) : Clause (PropVar n) :=
  (cycleEdges cycle).filterMap fun e =>
    let (i, j) := normalizeEdge e
    if h : i < j then some (Literal.neg (.edge i j h)) else none

/-- Encode Cₖ-free constraint: forbid all k-cycles.
    Matches pysms graph_builder.py:ckFree -/
def encodeCkFree (n k : Nat) : CNF (PropVar n) :=
  if k < 3 then []  -- No cycles of length < 3
  else (canonicalCycles n k).map forbidCycleClause

/-! ## Basic Minimum Girth Encoding

Forbid all cycles of length < g by calling ckFree for each length 3..g-1.
This is the naive O(n^{g-1}) approach.

Matches pysms graph_builder.py:minGirth
-/

/-- Encode minimum girth constraint (basic version).
    Forbids all cycles of length 3, 4, ..., g-1. -/
def encodeMinGirth (n g : Nat) : CNF (PropVar n) :=
  if g ≤ 3 then []  -- Girth ≥ 3 is always satisfied (no self-loops or multi-edges)
  else
    -- Forbid cycles of length 3 up to g-1
    (List.range (g - 3)).foldl
      (fun acc l => acc ++ encodeCkFree n (l + 3))
      []

/-! ## Compact Minimum Girth Encoding

Distance-based encoding that avoids enumerating all cycles.
Key insight: for edge (i,j), a cycle through it has length 1 + dist(i,j,without edge).
So we track reachability from i and forbid short paths that would create short cycles.

Matches pysms graph_builder.py:minGirthCompact

For each pair (i,j) with i < j:
1. Initialize reached[k] = edge(i,k) for k > i, k ≠ j
2. Iterate (g-4) times to extend reachability by one hop each time
3. Add constraint: ¬edge(i,j) ∨ ¬edge(j,k) ∨ ¬reached[k]
   This forbids: edge(i,j) ∧ edge(j,k) ∧ reached[k] (would form short cycle)
-/

/-- Vertices to track reachability for: k where k > i and k ≠ i and k ≠ j.
    Matches the filter condition in pysms: k not in [i, j] and k > i -/
def reachabilityVertices (n : Nat) (i j : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun k =>
    k.val > i.val && k ≠ i && k ≠ j

/-- Build the compact minimum girth encoding.
    Returns (CNF clauses, number of auxiliary variables used). -/
def encodeMinGirthCompactAux (n g : Nat) (auxOffset : Nat) : CNF (PropVar n) × Nat :=
  if g ≤ 3 then ([], 0)
  else
    let pairs := List.flatten <| (List.finRange n).map fun i =>
      ((List.finRange n).filter (i < ·)).map fun j => (i, j)

    -- Process each pair (i, j) and accumulate clauses + aux var count
    let (clauses, totalAux) := pairs.foldl
      (fun (accClauses, accAux) (i, j) =>
        let trackVerts := reachabilityVertices n i j
        if trackVerts.isEmpty then (accClauses, accAux)
        else
          -- Build encoding for this pair
          let (pairClauses, pairAux) := encodePairGirth n g i j trackVerts (auxOffset + accAux)
          (accClauses ++ pairClauses, accAux + pairAux))
      ([], 0)

    (clauses, totalAux)
where
  /-- Encode girth constraint for a single pair (i, j).
      Returns (clauses, aux vars used). -/
  encodePairGirth (n g : Nat) (i j : Fin n) (trackVerts : List (Fin n))
      (auxStart : Nat) : CNF (PropVar n) × Nat :=
    let numIterations := g - 4

    -- Initial reached: reached[k] = edge(i, k) for k in trackVerts
    -- We represent reached as a function trackVerts → PropVar
    let initialReached : Fin n → PropVar n := fun k =>
      if hik : i < k then .edge i k hik
      else if hki : k < i then .edge k i hki
      else .aux 0  -- dummy, shouldn't happen for trackVerts

    if numIterations = 0 then
      -- No iterations needed (girth 4: just forbid triangles through (i,j))
      let finalClauses := trackVerts.filterMap fun k =>
        -- Clause: ¬edge(i,j) ∨ ¬edge(j,k) ∨ ¬reached[k]
        if hij : i < j then
          let edgeIJ := PropVar.edge i j hij
          let edgeJK :=
            if hjk : j < k then PropVar.edge j k hjk
            else if hkj : k < j then PropVar.edge k j hkj
            else PropVar.aux 0
          let reachedK := initialReached k
          some [Literal.neg edgeIJ, Literal.neg edgeJK, Literal.neg reachedK]
        else none
      (finalClauses, 0)
    else
      -- Need auxiliary variables for reachability extension
      -- Each iteration creates |trackVerts| new aux vars
      let auxPerIteration := trackVerts.length
      let totalAux := numIterations * auxPerIteration

      -- Build mapping from (iteration, vertex) to aux var index
      let getReachedVar (iter : Nat) (kIdx : Nat) : PropVar n :=
        if iter = 0 then
          -- Initial iteration uses edge variables
          match trackVerts[kIdx]? with
          | some k => initialReached k
          | none => .aux 0
        else
          -- Subsequent iterations use aux vars
          .aux (auxStart + (iter - 1) * auxPerIteration + kIdx)

      -- Generate clauses for each iteration
      let iterClauses := (List.range numIterations).foldl
        (fun acc iter =>
          let newClauses := trackVerts.mapIdx (fun kIdx k =>
            let reachedPrev := getReachedVar iter kIdx
            let reachedNew := getReachedVar (iter + 1) kIdx

            -- Clause 1: already reached → still reached
            -- ¬reached[k] ∨ reachedNew[k]
            let c1 := [Literal.neg reachedPrev, Literal.pos reachedNew]

            -- Clause 2: for each l in trackVerts, l ≠ k:
            -- reached[l] ∧ edge(k,l) → reachedNew[k]
            -- i.e., ¬edge(k,l) ∨ ¬reached[l] ∨ reachedNew[k]
            let c2s := trackVerts.mapIdx (fun lIdx l =>
              if l = k then []
              else
                let reachedL := getReachedVar iter lIdx
                let edgeKL :=
                  if hkl : k < l then PropVar.edge k l hkl
                  else if hlk : l < k then PropVar.edge l k hlk
                  else PropVar.aux 0
                [[Literal.neg edgeKL, Literal.neg reachedL, Literal.pos reachedNew]])
            |>.flatten

            [c1] ++ c2s)
          |>.flatten
          acc ++ newClauses)
        []

      -- Final constraints: ¬edge(i,j) ∨ ¬edge(j,k) ∨ ¬reached[k]
      let finalClauses := trackVerts.mapIdx (fun kIdx k =>
        if hij : i < j then
          let edgeIJ := PropVar.edge i j hij
          let edgeJK :=
            if hjk : j < k then PropVar.edge j k hjk
            else if hkj : k < j then PropVar.edge k j hkj
            else PropVar.aux 0
          let reachedK := getReachedVar numIterations kIdx
          [[Literal.neg edgeIJ, Literal.neg edgeJK, Literal.neg reachedK]]
        else [])
      |>.flatten

      (iterClauses ++ finalClauses, totalAux)

/-- Encode minimum girth constraint (compact version).
    More efficient than encodeMinGirth for large girth values.
    Matches pysms graph_builder.py:minGirthCompact -/
def encodeMinGirthCompact (n g : Nat) : CNF (PropVar n) :=
  (encodeMinGirthCompactAux n g 0).1

end LeanSMS.Encode
