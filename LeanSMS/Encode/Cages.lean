/-
  LeanSMS - Cages Problem Encoding

  Encodes the graph cages problem: a (k,g)-cage is the smallest k-regular graph
  of girth g. We encode the violation property:
    ∀ v, G.degree v ≤ k  ∧  ∀ v, k ≤ G.degree v  ∧  GirthAtLeast G g

  The encoding combines three parts with non-overlapping aux var ranges:
  1. Girth: encodeMinGirthCompactAux n g 0 — aux vars in [0, girthAuxEnd)
  2. MaxDegree: encodeMaxDegree_fold n k — aux vars in [girthAuxEnd, girthAuxEnd + maxAuxCount)
  3. MinDegree: encodeMinDegree_fold n k — aux vars in [girthAuxEnd + maxAuxCount, ...)
-/

import LeanSMS.Core.CNF
import LeanSMS.Core.Constraint
import LeanSMS.Encode.DegreeConstraints
import LeanSMS.Encode.GirthConstraints
import LeanSMS.Encode.DegreeConstraintsProof

namespace LeanSMS.Encode

open LeanSMS

/-! ## Auxiliary Variable Counting -/

/-- Number of auxiliary variables used by the girth encoding -/
def girthAuxCount (n g : Nat) : Nat :=
  (encodeMinGirthCompactAux n g 0).2

/-- Number of auxiliary variables used by the max degree encoding -/
def maxDegreeAuxCount (n k : Nat) : Nat :=
  (encodeMaxDegree_fold n k (List.finRange n) [] 0).2

/-! ## Combined Cages Encoding -/

/-- Encode the cages violation property: k-regular girth-g graph on n vertices.
    Combines girth, max degree, and min degree constraints. -/
def encodeCages (n k g : Nat) : CNF (PropVar n) :=
  let girthAuxEnd := girthAuxCount n g
  let girthCNF := (encodeMinGirthCompactAux n g 0).1
  let maxAuxCount := maxDegreeAuxCount n k
  let maxDegCNF := (encodeMaxDegree_fold n k (List.finRange n) [] girthAuxEnd).1
  let minDegCNF := (encodeMinDegree_fold n k (List.finRange n) [] (girthAuxEnd + maxAuxCount)).1
  girthCNF ++ maxDegCNF ++ minDegCNF

/-! ## Verification Tests -/

-- Test: encodeCages produces non-empty CNF for (3,5)-cage on 8 vertices
#guard (encodeCages 8 3 5).length > 0

-- Test: girth part is non-empty for g=5
#guard (encodeMinGirth 8 5).length > 0

-- Test: maxDegreeAuxCount is computed correctly for small cases
#guard maxDegreeAuxCount 4 2 > 0

-- Test: encodeCages for trivial case (k=1, g=3, n=3) produces some clauses
#guard (encodeCages 3 1 3).length > 0

end LeanSMS.Encode
