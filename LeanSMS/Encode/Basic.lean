/-
  LeanSMS - Encoding Infrastructure
  General definitions for constraint encoding and CNF conversion
-/

import LeanSMS.Encode.TriangleFree
import LeanSMS.Encode.CliqueFree
import LeanSMS.Encode.DegreeConstraints
import LeanSMS.Encode.GirthConstraints
import LeanSMS.Encode.MurtySimon

namespace LeanSMS

namespace Encode

/-- Encode a single constraint to CNF.
    This is the main dispatcher that routes each constraint type to its encoding.

    Note: For constraints that require auxiliary variables (diameter2Critical, minEdges),
    this function uses a default auxiliary offset starting after edge variables.
    For more control over auxiliary variable allocation, use the underlying
    encoding functions directly (e.g., encodeDiameter2Critical, encodeMinEdges). -/
def encodeConstraint : Constraint n → CNF (PropVar n)
  | .triangleFree => encodeTriangleFree n
  | .cliqueFree k => encodeCliqueFree n k
  | .minDegree d => encodeMinDegree n d
  | .maxDegree d => encodeMaxDegree n d
  | .ckFree k => encodeCkFree n k
  | .minGirth g => encodeMinGirth n g
  | .minGirthCompact g => encodeMinGirthCompact n g
  | .diameter2 => encodeDiameter2 n (PropVar.edgeVarCount n)
  | .diameter2Critical => encodeDiameter2Critical n (PropVar.edgeVarCount n)
  | .nonBipartite => encodeNonBipartite n (PropVar.edgeVarCount n)
  | .minEdges m => (encodeMinEdges n m (PropVar.edgeVarCount n)).1

/-- Encode a full graph specification to CNF.
    Concatenates encodings for all constraints in the specification. -/
def encodeSpec (spec : GraphSpec n) : CNF (PropVar n) :=
  spec.constraints.foldl (fun acc c => acc ++ encodeConstraint c) CNF.empty

/-- Convert encoding to CNF with Nat variables (0-indexed).
    This format is compatible with Std.LRAT checker.
    For DIMACS file output, use DIMACS.toDimacs which shifts to 1-indexed. -/
def toNatCNF (f : CNF (PropVar n)) : CNF Nat :=
  propCNFToNatCNF n f

/-- Alias for backward compatibility -/
abbrev toDimacsCNF (f : CNF (PropVar n)) : CNF Nat := toNatCNF f

end Encode

end LeanSMS
