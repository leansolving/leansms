/-
  LeanSMS - Lean Frontend for SAT Modulo Symmetries
  Main module exporting all components
-/

-- Core
import LeanSMS.Core.PropVar
import LeanSMS.Core.CNF
import LeanSMS.Core.Constraint
import LeanSMS.Core.LexOrder
import LeanSMS.Core.GraphPerm
import LeanSMS.Core.SymBreakClause

-- Encodings
import LeanSMS.Encode.Basic
import LeanSMS.Encode.TriangleFree
import LeanSMS.Encode.CliqueFree
import LeanSMS.Encode.DegreeConstraints
import LeanSMS.Encode.GirthConstraints
import LeanSMS.Encode.SequentialCounter
import LeanSMS.Encode.Cages
import LeanSMS.Encode.MurtySimon

-- Encoding proofs
import LeanSMS.Encode.TriangleFreeProof
import LeanSMS.Encode.CliqueFreeProof
import LeanSMS.Encode.DegreeConstraintsProof
import LeanSMS.Encode.GirthConstraintsProof
import LeanSMS.Encode.SequentialCounterProof
import LeanSMS.Encode.CagesProof
import LeanSMS.Encode.MurtySimonProof

-- Verification
import LeanSMS.Verify.SymBreakSound
import LeanSMS.Verify.TrustModel

-- Parsing
import LeanSMS.Parse.SymBreakJSON

-- Note: Theorems/ and Examples/ import LeanSMS themselves,
-- so they must be imported separately to avoid circular dependencies.
