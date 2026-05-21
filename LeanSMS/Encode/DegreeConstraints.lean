/-
  LeanSMS - Degree Constraint Encoding
  Encodes min/max degree constraints using sequential counter

  For a vertex v in a graph on n vertices:
  - maxDegree(v) ≤ d: at most d edges incident to v
  - minDegree(v) ≥ d: at least d edges incident to v
-/

import LeanSMS.Core.CNF
import LeanSMS.Core.Constraint
import LeanSMS.Encode.SequentialCounter

namespace LeanSMS.Encode

open LeanSMS

/-! ## Edge Variables for a Vertex

For vertex v, we collect all edge variables {v,w} where w ≠ v.
Due to PropVar.edge requiring i < j, we need to handle both cases:
- When w < v: use .edge w v
- When v < w: use .edge v w
-/

/-- Get all edge variables incident to vertex v.
    Returns PropVar.edge variables in order of the other endpoint. -/
def vertexEdgeVars (n : Nat) (v : Fin n) : List (PropVar n) :=
  (List.finRange n).filterMap fun w =>
    if hlt : v.val < w.val then
      some (.edge v w hlt)
    else if hgt : w.val < v.val then
      some (.edge w v hgt)
    else
      none

/-- Number of edge variables for a vertex (should be n-1) -/
def vertexEdgeVarsCount (n : Nat) (v : Fin n) : Nat :=
  (vertexEdgeVars n v).length

/-- Test: vertex edge count equals n-1 for n=4 -/
def testVertexEdgeCount4 : Bool :=
  vertexEdgeVarsCount 4 ⟨0, by decide⟩ = 3 &&
  vertexEdgeVarsCount 4 ⟨1, by decide⟩ = 3 &&
  vertexEdgeVarsCount 4 ⟨2, by decide⟩ = 3 &&
  vertexEdgeVarsCount 4 ⟨3, by decide⟩ = 3

#guard testVertexEdgeCount4

/-! ## Maximum Degree Encoding

Encode "max degree ≤ d" as "at most d edges incident to each vertex".
Uses sequential counter for each vertex.
-/

/-- Encode "degree(v) ≤ d" for a single vertex using sequential counter.
    Returns (CNF clauses, number of auxiliary variables used). -/
def encodeMaxDegreeVertex (n : Nat) (v : Fin n) (d : Nat)
    (auxOffset : Nat) : CNF (PropVar n) × Nat :=
  let edgeVars := vertexEdgeVars n v
  encodeAtMostK n edgeVars d auxOffset

/-- Encode "max degree ≤ d" for all vertices.
    Combines sequential counter encodings for each vertex. -/
def encodeMaxDegree (n : Nat) (d : Nat) : CNF (PropVar n) :=
  let vertices := List.finRange n
  let (cnfs, _) := vertices.foldl
    (fun (acc, offset) v =>
      let (cnf, used) := encodeMaxDegreeVertex n v d offset
      (acc ++ cnf, offset + used))
    ([], 0)
  cnfs

/-! ## Minimum Degree Encoding

Encode "min degree ≥ d" as "at least d edges incident to each vertex".
Uses encodeAtLeastK from SequentialCounter.
-/

/-- Encode "degree(v) ≥ d" for a single vertex using sequential counter.
    Returns (CNF clauses, number of auxiliary variables used). -/
def encodeMinDegreeVertex (n : Nat) (v : Fin n) (d : Nat)
    (auxOffset : Nat) : CNF (PropVar n) × Nat :=
  let edgeVars := vertexEdgeVars n v
  encodeAtLeastK n edgeVars d auxOffset

/-- Encode "min degree ≥ d" for all vertices.
    Combines sequential counter encodings for each vertex. -/
def encodeMinDegree (n : Nat) (d : Nat) : CNF (PropVar n) :=
  let vertices := List.finRange n
  let (cnfs, _) := vertices.foldl
    (fun (acc, offset) v =>
      let (cnf, used) := encodeMinDegreeVertex n v d offset
      (acc ++ cnf, offset + used))
    ([], 0)
  cnfs

/-! ## Integration with Constraint Encoding -/

/-- Encode a degree constraint to CNF -/
def encodeDegreeConstraint (n : Nat) (c : Constraint n) : CNF (PropVar n) :=
  match c with
  | .minDegree d => encodeMinDegree n d
  | .maxDegree d => encodeMaxDegree n d
  | _ => []  -- Other constraints handled elsewhere

/-! ## Verification Tests -/

/-- Test: encodeMaxDegree for n=3, d=1 produces non-empty CNF -/
def testMaxDegree3_1 : Bool :=
  let cnf := encodeMaxDegree 3 1
  cnf.length > 0

#guard testMaxDegree3_1

/-- Test: encodeMaxDegree for n=3, d=2 (always SAT since max possible degree is 2) -/
def testMaxDegree3_2 : Bool :=
  let cnf := encodeMaxDegree 3 2
  -- For n=3, each vertex has 2 edge variables, so d≥2 is trivially satisfied
  cnf.length = 0

#guard testMaxDegree3_2

/-- Test: encodeMinDegree for n=4, d=1 produces non-empty CNF -/
def testMinDegree4_1 : Bool :=
  let cnf := encodeMinDegree 4 1
  cnf.length > 0

#guard testMinDegree4_1

/-- Test: encodeMinDegree for n=3, d=0 (always SAT) -/
def testMinDegree3_0 : Bool :=
  let cnf := encodeMinDegree 3 0
  cnf.length = 0

#guard testMinDegree3_0

end LeanSMS.Encode
