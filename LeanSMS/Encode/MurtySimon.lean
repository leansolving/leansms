/-
  LeanSMS - Murty-Simon Conjecture Encoding
  Encodes diameter-2-critical graph constraints for testing the Murty-Simon conjecture.

  Reference implementation: sms-cpp-impl/encodings/murty_simon.py
                           sms-cpp-impl/pysms/graph_builder.py:diameter2critical

  The Murty-Simon conjecture states that every diameter-2-critical graph on n vertices
  has at most ⌊n²/4⌋ edges. This encoding searches for potential counterexamples.

  A graph is diameter-2-critical (D2C) if:
  1. Diameter = 2: Every pair of vertices has distance at most 2
  2. Critical: Removing any edge increases the diameter

  The encoding also excludes bipartite graphs (since K_{n/2,n/2} is the extremal example
  but is not D2C when both partitions have ≥2 vertices).
-/

import LeanSMS.Core.CNF
import LeanSMS.Core.Constraint
import LeanSMS.Encode.SequentialCounter

namespace LeanSMS.Encode

open LeanSMS

/-! ## Semantic Definitions -/

abbrev IsDiameter2 := @Constraint.IsDiameter2

abbrev IsCriticalEdge := @Constraint.IsCriticalEdge

abbrev IsDiameter2Critical := @Constraint.IsDiameter2Critical

abbrev HasNonBipartiteWitness := @Constraint.HasNonBipartiteWitnessOrdered

abbrev HasFirstNeighborhoodWitness := @Constraint.HasFirstNeighborhoodWitnessOrdered

abbrev EdgeCount := @Constraint.EdgeCount

abbrev IsBipartite := @Constraint.IsBipartite


abbrev IsNonBipartite := @Constraint.IsNonBipartite

abbrev nonBipartite_diameter2_witness_exists := @Constraint.nonBipartite_diameter2_witness_exists


/-! ## Auxiliary Variable Indexing for Murty-Simon Encoding

The encoding uses auxiliary variables:
- commonNeighbor[(i,j,k)]: true iff k is a common neighbor of i and j
- noCommonNeighbor[(i,j)]: true iff i and j have no common neighbor
- diameterIncreasing[(i,j,k,v1,v2)]: true iff removing edge (i,j) causes dist(v2,k) > 2
- nonBipartiteWitness[(u,v)]: true iff u,v are adjacent and both not adjacent to 0

We use a systematic indexing scheme for these auxiliary variables.
-/

/-- Count of vertex pairs (i,j) with i < j -/
def pairCount (n : Nat) : Nat := n * (n - 1) / 2

/-- Count of triples (i,j,k) with i < j and k ∉ {i,j} -/
def tripleCount (n : Nat) : Nat := pairCount n * (n - 2)

/-- Index for commonNeighbor[(i,j,k)] auxiliary variable.
    For each pair (i,j) with i < j, we have n-2 possible values of k.
    Index = pairIndex(i,j) * (n-2) + kIndex where kIndex skips i and j. -/
def commonNeighborIndex (n : Nat) (i j k : Fin n) (_hij : i < j) : Nat :=
  let pairIdx := i.val * (2 * n - i.val - 1) / 2 + (j.val - i.val - 1)
  -- k index skips i and j
  let kIdx := if k.val < i.val then k.val
              else if k.val < j.val then k.val - 1
              else k.val - 2
  pairIdx * (n - 2) + kIdx

/-- Index for noCommonNeighbor[(i,j)] auxiliary variable.
    Comes after all commonNeighbor variables. -/
def noCommonNeighborIndex (n : Nat) (i j : Fin n) (_hij : i < j) : Nat :=
  let pairIdx := i.val * (2 * n - i.val - 1) / 2 + (j.val - i.val - 1)
  tripleCount n + pairIdx

/-- Start index for diameterIncreasing variables -/
def diameterIncreasingStart (n : Nat) : Nat :=
  tripleCount n + pairCount n

/-- Index for diameterIncreasing variable.
    For edge (i,j), vertex k, and direction (v1,v2) ∈ {(i,j), (j,i)}.
    Each pair (i,j) has 2*(n-2) such variables. -/
def diameterIncreasingIndex (n : Nat) (i j k : Fin n) (_hij : i < j) (isFirstDir : Bool) : Nat :=
  let pairIdx := i.val * (2 * n - i.val - 1) / 2 + (j.val - i.val - 1)
  let kIdx := if k.val < i.val then k.val
              else if k.val < j.val then k.val - 1
              else k.val - 2
  let dirOffset := if isFirstDir then 0 else n - 2
  diameterIncreasingStart n + pairIdx * (2 * (n - 2)) + dirOffset + kIdx

/-- Start index for nonBipartiteWitness variables -/
def nonBipartiteWitnessStart (n : Nat) : Nat :=
  diameterIncreasingStart n + pairCount n * (2 * (n - 2))

/-- Index for nonBipartiteWitness[(u,v)] where u,v > 0 and u < v.
    These witness that the second neighborhood of vertex 0 has an edge. -/
def nonBipartiteWitnessIndex (n : Nat) (u v : Fin n) (_huv : u < v) (_hu0 : 0 < u.val) : Nat :=
  let uVal := u.val - 1  -- shift to 0-based for pairs starting at u=1
  let pairIdx := uVal * (2 * (n - 1) - uVal - 1) / 2 + (v.val - u.val - 1)
  nonBipartiteWitnessStart n + pairIdx

/-- Start index for firstNeighborhoodWitness variables (after second-neighborhood witnesses) -/
def firstNeighborhoodWitnessStart (n : Nat) : Nat :=
  nonBipartiteWitnessStart n + (n - 1) * (n - 2) / 2

/-- Index for firstNeighborhoodWitness[(x,y)] where 0 < x < y.
    These witness that the first neighborhood of vertex 0 has an edge (triangle through 0). -/
def firstNeighborhoodWitnessIndex (n : Nat) (x y : Fin n) (_hxy : x < y) (_hx0 : 0 < x.val) : Nat :=
  let xVal := x.val - 1  -- shift to 0-based
  let pairIdx := xVal * (2 * (n - 1) - xVal - 1) / 2 + (y.val - x.val - 1)
  firstNeighborhoodWitnessStart n + pairIdx

/-- Total auxiliary variable count for the Murty-Simon encoding.
    Includes: commonNeighbor, noCommonNeighbor, diameterIncreasing,
    nonBipartiteWitness (N₂), and firstNeighborhoodWitness (N₁). -/
def murtySimonAuxCount (n : Nat) : Nat :=
  if n ≤ 2 then 0
  else
    let firstNeighborhoodCount := (n - 1) * (n - 2) / 2
    firstNeighborhoodWitnessStart n + firstNeighborhoodCount

/-! ## Helper Functions -/

/-- Get all vertices k ≠ i and k ≠ j -/
def otherVertices (n : Nat) (i j : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun k => k ≠ i && k ≠ j

/-- Get all pairs (i,j) with i < j -/
def allPairs (n : Nat) : List (Fin n × Fin n) :=
  List.flatten <| (List.finRange n).map fun i =>
    ((List.finRange n).filter (i < ·)).map fun j => (i, j)

/-- Get edge variable for pair (i,j), handling the ordering requirement -/
def edgeVar (i j : Fin n) : PropVar n :=
  if h : i < j then .edge i j h
  else if h' : j < i then .edge j i h'
  else .aux 0  -- dummy, shouldn't happen for i ≠ j

/-! ## Common Neighbor Encoding

For each triple (i,j,k) with i < j and k ∉ {i,j}:
  commonNeighbor[(i,j,k)] ⟺ edge(i,k) ∧ edge(j,k)

CNF encoding of AND gate:
  commonNeighbor → edge(i,k): ¬commonNeighbor ∨ edge(i,k)
  commonNeighbor → edge(j,k): ¬commonNeighbor ∨ edge(j,k)
  edge(i,k) ∧ edge(j,k) → commonNeighbor: ¬edge(i,k) ∨ ¬edge(j,k) ∨ commonNeighbor
-/

/-- Encode commonNeighbor[(i,j,k)] ⟺ edge(i,k) ∧ edge(j,k) -/
def encodeCommonNeighborVar (n : Nat) (i j k : Fin n) (hij : i < j)
    (auxOffset : Nat) : CNF (PropVar n) :=
  if k = i || k = j then []
  else
    let cnVar := PropVar.aux (auxOffset + commonNeighborIndex n i j k hij)
    let edgeIK := edgeVar i k
    let edgeJK := edgeVar j k
    [
      -- cnVar → edge(i,k)
      [Literal.neg cnVar, Literal.pos edgeIK],
      -- cnVar → edge(j,k)
      [Literal.neg cnVar, Literal.pos edgeJK],
      -- edge(i,k) ∧ edge(j,k) → cnVar
      [Literal.neg edgeIK, Literal.neg edgeJK, Literal.pos cnVar]
    ]

/-- Encode all commonNeighbor variables -/
def encodeAllCommonNeighbors (n : Nat) (auxOffset : Nat) : CNF (PropVar n) :=
  (allPairs n).flatMap fun (i, j) =>
    if hij : i < j then
      (otherVertices n i j).flatMap fun k =>
        encodeCommonNeighborVar n i j k hij auxOffset
    else []

/-! ## No Common Neighbor Encoding

For each pair (i,j) with i < j:
  noCommonNeighbor[(i,j)] is true only if i and j have no common neighbor.

This is encoded as: ∀k: commonNeighbor[(i,j,k)] → ¬noCommonNeighbor[(i,j)]
Equivalently: ¬commonNeighbor[(i,j,k)] ∨ ¬noCommonNeighbor[(i,j)]
-/

/-- Encode noCommonNeighbor[(i,j)] constraints -/
def encodeNoCommonNeighborVar (n : Nat) (i j : Fin n) (hij : i < j)
    (auxOffset : Nat) : CNF (PropVar n) :=
  let ncnVar := PropVar.aux (auxOffset + noCommonNeighborIndex n i j hij)
  (otherVertices n i j).map fun k =>
    let cnVar := PropVar.aux (auxOffset + commonNeighborIndex n i j k hij)
    -- commonNeighbor[(i,j,k)] → ¬noCommonNeighbor[(i,j)]
    [Literal.neg cnVar, Literal.neg ncnVar]

/-- Encode all noCommonNeighbor variables -/
def encodeAllNoCommonNeighbors (n : Nat) (auxOffset : Nat) : CNF (PropVar n) :=
  (allPairs n).flatMap fun (i, j) =>
    if hij : i < j then
      encodeNoCommonNeighborVar n i j hij auxOffset
    else []

/-! ## Diameter ≤ 2 Encoding

For every pair (i,j) with i < j:
  edge(i,j) ∨ ∃k: commonNeighbor[(i,j,k)]

This ensures that every pair of vertices is either adjacent or has a common neighbor.
-/

/-- Encode diameter ≤ 2 for pair (i,j) -/
def encodeDiameter2Pair (n : Nat) (i j : Fin n) (hij : i < j)
    (auxOffset : Nat) : Clause (PropVar n) :=
  let edgeIJ := PropVar.edge i j hij
  let commonNeighborLits := (otherVertices n i j).map fun k =>
    let cnVar := PropVar.aux (auxOffset + commonNeighborIndex n i j k hij)
    Literal.pos cnVar
  Literal.pos edgeIJ :: commonNeighborLits

/-- Encode diameter ≤ 2 for all pairs -/
def encodeDiameter2 (n : Nat) (auxOffset : Nat) : CNF (PropVar n) :=
  (allPairs n).filterMap fun (i, j) =>
    if hij : i < j then
      some (encodeDiameter2Pair n i j hij auxOffset)
    else none

/-! ## Criticality Encoding

For each edge (i,j), removing it must increase the diameter.
Either:
1. i and j have no common neighbor (so removing (i,j) breaks dist(i,j) ≤ 2), OR
2. There exists some vertex k and direction (v1,v2) such that removing (i,j)
   causes dist(v2,k) > 2.

For diameterIncreasing[(i,j,k,v1,v2)] to be true:
- v1 is adjacent to k
- v2 is NOT adjacent to k
- v2 and k have no common neighbor other than v1
-/

/-- Encode diameterIncreasing variable constraints.
    diameterIncreasing is true when:
    - v1 adjacent to k: edge(v1,k)
    - v2 NOT adjacent to k: ¬edge(v2,k)
    - v2,k have no common neighbor l ≠ {i,j,k}: ∀l: ¬commonNeighbor[(v2,k,l)]

    This is encoded as implications:
    - diameterIncreasing → edge(v1,k)
    - diameterIncreasing → ¬edge(v2,k)
    - ∀l ≠ {i,j,k}: diameterIncreasing → ¬commonNeighbor[(min(v2,k),max(v2,k),l)]
-/
def encodeDiameterIncreasingVar (n : Nat) (i j k : Fin n) (hij : i < j) (isFirstDir : Bool)
    (auxOffset : Nat) : CNF (PropVar n) :=
  if k = i || k = j then []
  else
    let diVar := PropVar.aux (auxOffset + diameterIncreasingIndex n i j k hij isFirstDir)
    -- v1 = i, v2 = j if isFirstDir, else v1 = j, v2 = i
    let (v1, v2) := if isFirstDir then (i, j) else (j, i)
    let edgeV1K := edgeVar v1 k
    let edgeV2K := edgeVar v2 k

    -- Clause 1: diVar → edge(v1,k)
    let c1 := [Literal.pos edgeV1K, Literal.neg diVar]

    -- Clause 2: diVar → ¬edge(v2,k)
    let c2 := [Literal.neg edgeV2K, Literal.neg diVar]

    -- Clauses 3: For each l ≠ {i,j,k}: diVar → ¬commonNeighbor[(v2,k,l)]
    -- The commonNeighbor var uses min(v2,k) and max(v2,k) as the pair
    let (v2k_lo, v2k_hi) := if v2 < k then (v2, k) else (k, v2)
    let c3s := (List.finRange n).filterMap fun l =>
      if l = i || l = j || l = k then none
      else
        if hv2k : v2k_lo < v2k_hi then
          let cnVar := PropVar.aux (auxOffset + commonNeighborIndex n v2k_lo v2k_hi l hv2k)
          some [Literal.neg cnVar, Literal.neg diVar]
        else none

    [c1, c2] ++ c3s

/-- Encode all diameterIncreasing variables for a given edge (i,j) -/
def encodeDiameterIncreasingForEdge (n : Nat) (i j : Fin n) (hij : i < j)
    (auxOffset : Nat) : CNF (PropVar n) :=
  (otherVertices n i j).flatMap fun k =>
    encodeDiameterIncreasingVar n i j k hij true auxOffset ++
    encodeDiameterIncreasingVar n i j k hij false auxOffset

/-- Encode the criticality clause for edge (i,j):
    ¬edge(i,j) ∨ noCommonNeighbor[(i,j)] ∨ ∃(k,dir): diameterIncreasing[(i,j,k,dir)] -/
def encodeCriticalityClause (n : Nat) (i j : Fin n) (hij : i < j)
    (auxOffset : Nat) : Clause (PropVar n) :=
  let edgeIJ := PropVar.edge i j hij
  let ncnVar := PropVar.aux (auxOffset + noCommonNeighborIndex n i j hij)

  -- diameterIncreasing literals for all k and both directions
  let diLits := (otherVertices n i j).flatMap fun k =>
    let di1 := PropVar.aux (auxOffset + diameterIncreasingIndex n i j k hij true)
    let di2 := PropVar.aux (auxOffset + diameterIncreasingIndex n i j k hij false)
    [Literal.pos di1, Literal.pos di2]

  [Literal.neg edgeIJ, Literal.pos ncnVar] ++ diLits

/-- Encode criticality for all edges -/
def encodeCriticality (n : Nat) (auxOffset : Nat) : CNF (PropVar n) :=
  -- First encode all diameterIncreasing variable definitions
  let diVarClauses := (allPairs n).flatMap fun (i, j) =>
    if hij : i < j then
      encodeDiameterIncreasingForEdge n i j hij auxOffset
    else []

  -- Then encode the criticality clauses
  let critClauses := (allPairs n).filterMap fun (i, j) =>
    if hij : i < j then
      some (encodeCriticalityClause n i j hij auxOffset)
    else none

  diVarClauses ++ critClauses

/-! ## Non-Bipartite Encoding

Exclude bipartite graphs by requiring the second neighborhood of vertex 0 to have an edge.
For vertices u,v with 0 < u < v:
  nonBipartiteWitness[(u,v)] ⟺ edge(u,v) ∧ ¬edge(0,u) ∧ ¬edge(0,v)

Then we require: ∃(u,v): nonBipartiteWitness[(u,v)]
-/

/-- Encode nonBipartiteWitness[(u,v)] variable.
    Witness is true iff: edge(u,v) ∧ ¬edge(0,u) ∧ ¬edge(0,v) -/
def encodeNonBipartiteWitnessVar (n : Nat) (u v : Fin n) (huv : u < v) (hu0 : 0 < u.val)
    (auxOffset : Nat) : CNF (PropVar n) :=
  let witnessVar := PropVar.aux (auxOffset + nonBipartiteWitnessIndex n u v huv hu0)
  let v0 : Fin n := ⟨0, Nat.lt_of_lt_of_le hu0 (Nat.le_of_lt u.isLt)⟩
  let edgeUV := PropVar.edge u v huv
  -- edge(0,u) where 0 < u
  let edge0U := if h0u : v0 < u then PropVar.edge v0 u h0u else PropVar.aux 0
  -- edge(0,v) where 0 < v (since 0 < u < v)
  let edge0V := if h0v : v0 < v then PropVar.edge v0 v h0v else PropVar.aux 0

  [
    -- witnessVar → edge(u,v)
    [Literal.neg witnessVar, Literal.pos edgeUV],
    -- witnessVar → ¬edge(0,u)
    [Literal.neg witnessVar, Literal.neg edge0U],
    -- witnessVar → ¬edge(0,v)
    [Literal.neg witnessVar, Literal.neg edge0V],
    -- edge(u,v) ∧ ¬edge(0,u) ∧ ¬edge(0,v) → witnessVar
    [Literal.neg edgeUV, Literal.pos edge0U, Literal.pos edge0V, Literal.pos witnessVar]
  ]

/-- Get all pairs (u,v) with 0 < u < v -/
def nonBipartitePairs (n : Nat) : List (Fin n × Fin n) :=
  List.flatten <| (List.finRange n).filterMap fun u =>
    if _hu0 : 0 < u.val then
      some <| ((List.finRange n).filter (u < ·)).map fun v => (u, v)
    else none

/-- Encode all nonBipartiteWitness variables -/
def encodeNonBipartiteWitnesses (n : Nat) (auxOffset : Nat) : CNF (PropVar n) :=
  (nonBipartitePairs n).flatMap fun (u, v) =>
    if huv : u < v then
      if hu0 : 0 < u.val then
        encodeNonBipartiteWitnessVar n u v huv hu0 auxOffset
      else []
    else []

/-- Encode firstNeighborhoodWitness[(x,y)] variable.
    Witness is true iff: edge(0,x) ∧ edge(0,y) ∧ edge(x,y) (triangle through 0) -/
def encodeFirstNeighborhoodWitnessVar (n : Nat) (x y : Fin n) (hxy : x < y) (hx0 : 0 < x.val)
    (auxOffset : Nat) : CNF (PropVar n) :=
  let witnessVar := PropVar.aux (auxOffset + firstNeighborhoodWitnessIndex n x y hxy hx0)
  let v0 : Fin n := ⟨0, Nat.lt_of_lt_of_le hx0 (Nat.le_of_lt x.isLt)⟩
  let edgeXY := PropVar.edge x y hxy
  let edge0X := if h0x : v0 < x then PropVar.edge v0 x h0x else PropVar.aux 0
  let edge0Y := if h0y : v0 < y then PropVar.edge v0 y h0y else PropVar.aux 0

  [
    -- witnessVar → edge(x,y)
    [Literal.neg witnessVar, Literal.pos edgeXY],
    -- witnessVar → edge(0,x)
    [Literal.neg witnessVar, Literal.pos edge0X],
    -- witnessVar → edge(0,y)
    [Literal.neg witnessVar, Literal.pos edge0Y],
    -- edge(0,x) ∧ edge(0,y) ∧ edge(x,y) → witnessVar
    [Literal.neg edge0X, Literal.neg edge0Y, Literal.neg edgeXY, Literal.pos witnessVar]
  ]

/-- Get all pairs (x,y) with 0 < x < y (same as nonBipartitePairs, reused) -/
def firstNeighborhoodPairs (n : Nat) : List (Fin n × Fin n) := nonBipartitePairs n

/-- Encode all firstNeighborhoodWitness variables -/
def encodeFirstNeighborhoodWitnesses (n : Nat) (auxOffset : Nat) : CNF (PropVar n) :=
  (firstNeighborhoodPairs n).flatMap fun (x, y) =>
    if hxy : x < y then
      if hx0 : 0 < x.val then
        encodeFirstNeighborhoodWitnessVar n x y hxy hx0 auxOffset
      else []
    else []

/-- Encode the constraint that at least one witness must be true.
    This includes both first-neighborhood witnesses (triangles) and
    second-neighborhood witnesses. -/
def encodeNonBipartiteClause (n : Nat) (auxOffset : Nat) : CNF (PropVar n) :=
  -- Second neighborhood witnesses (existing)
  let secondNeighborhoodLits := (nonBipartitePairs n).filterMap fun (u, v) =>
    if huv : u < v then
      if hu0 : 0 < u.val then
        let witnessVar := PropVar.aux (auxOffset + nonBipartiteWitnessIndex n u v huv hu0)
        some (Literal.pos witnessVar)
      else none
    else none

  -- First neighborhood witnesses (new - triangles through 0)
  let firstNeighborhoodLits := (firstNeighborhoodPairs n).filterMap fun (x, y) =>
    if hxy : x < y then
      if hx0 : 0 < x.val then
        let witnessVar := PropVar.aux (auxOffset + firstNeighborhoodWitnessIndex n x y hxy hx0)
        some (Literal.pos witnessVar)
      else none
    else none

  let allWitnessLits := secondNeighborhoodLits ++ firstNeighborhoodLits
  if allWitnessLits.isEmpty then []
  else [allWitnessLits]

/-- Encode complete non-bipartite constraint -/
def encodeNonBipartite (n : Nat) (auxOffset : Nat) : CNF (PropVar n) :=
  encodeNonBipartiteWitnesses n auxOffset ++        -- second neighborhood defs
  encodeFirstNeighborhoodWitnesses n auxOffset ++   -- first neighborhood defs
  encodeNonBipartiteClause n auxOffset              -- combined disjunction

/-! ## Edge Count Lower Bound

For the Murty-Simon conjecture, we search for counterexamples with at least ⌊n²/4⌋ edges.
-/

/-- Get all edge variables -/
def allEdgeVars (n : Nat) : List (PropVar n) :=
  (allPairs n).filterMap fun (i, j) =>
    if h : i < j then some (PropVar.edge i j h) else none

/-- Encode edge count lower bound: at least m edges -/
def encodeMinEdges (n : Nat) (m : Nat) (auxOffset : Nat) : CNF (PropVar n) × Nat :=
  let edgeVars := allEdgeVars n
  encodeAtLeastK n edgeVars m auxOffset

/-! ## Complete Murty-Simon Encoding -/

/-- Encode diameter-2-critical constraint (diameter 2 + criticality) -/
def encodeDiameter2Critical (n : Nat) (auxOffset : Nat) : CNF (PropVar n) :=
  encodeAllCommonNeighbors n auxOffset ++
  encodeAllNoCommonNeighbors n auxOffset ++
  encodeDiameter2 n auxOffset ++
  encodeCriticality n auxOffset

/-- Encode the full Murty-Simon conjecture search:
    - Diameter-2-critical graph
    - Non-bipartite (second neighborhood of 0 has an edge)
    - At least ⌊n²/4⌋ edges

    Returns (CNF, total auxiliary variables used) -/
def encodeMurtySimon (n : Nat) : CNF (PropVar n) × Nat :=
  if n ≤ 2 then ([], 0)
  else
    let auxOffset := PropVar.edgeVarCount n  -- Start aux vars after edge vars

    -- 1. Diameter-2-critical encoding
    let d2cClauses := encodeDiameter2Critical n auxOffset

    -- 2. Non-bipartite encoding
    let nonBipClauses := encodeNonBipartite n auxOffset

    -- 3. Edge count lower bound: ⌊n²/4⌋
    let m := n * n / 4
    let counterAuxOffset := auxOffset + murtySimonAuxCount n
    let (edgeClauses, counterAux) := encodeMinEdges n m counterAuxOffset

    let totalAux := murtySimonAuxCount n + counterAux
    (d2cClauses ++ nonBipClauses ++ edgeClauses, totalAux)

/-- Convenient version that just returns the CNF -/
def encodeMurtySimon' (n : Nat) : CNF (PropVar n) :=
  (encodeMurtySimon n).1



end LeanSMS.Encode
