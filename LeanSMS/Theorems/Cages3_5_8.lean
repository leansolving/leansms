/-
  LeanSMS - Cages Theorem for (k=3, g=5, n=8)

  THEOREM: There does not exist a 3-regular graph of girth ≥ 5 on 8 vertices.
-/

import LeanSMS
import LeanSMS.Theorems.CagesGeneral
import LeanSMS.Verify.TrustModel
import LeanSMS.Parse.SymBreakJSON

open LeanSMS CagesGeneral

namespace Cages3_5_8

/-! ## Configuration -/

/-- Configuration: 8 vertices, 3-regular, girth ≥ 5 -/
def cfg : CagesConfig := mkConfig 8 3 5

-- Verify the configuration
#guard cfg.vertices == 8
#guard cfg.regularity == 3
#guard cfg.girth == 5

/-! ## Symmetry-Breaking Certificate -/

def symBreakJSON : String := include_str "../../examples/cages_k3_g5_n8/symmetry.json"

def symBreakClausesParsed : List (SymBreakClause cfg.vertices) :=
  match Parse.parseSymBreakJSON cfg.vertices symBreakJSON with
  | .ok clauses => clauses
  | .error _ => []

/-- Symmetry-breaking certificate with automatic verification -/
def symBreakCert : SymBreakCertificate cfg.vertices where
  clauses := symBreakClausesParsed
  all_verified := by native_decide

/-! ## LRAT Proof -/

def lratProofString : String := include_str "../../examples/cages_k3_g5_n8/proof_sms.lrat"

def lratProofParsed : Array Std.Tactic.BVDecide.LRAT.IntAction :=
  match LRAT.parseProof lratProofString.toUTF8 with
  | .ok proof => proof
  | .error _ => #[]

/-! ## Combined CNF -/

/-- The combined CNF (computable version) -/
def combinedCNF : CNF Nat :=
  propCNFToNatCNF cfg.vertices (cagesEncoding cfg ++ symBreakCert.toPropCNF)

/-- The combined CNF matches what cagesSpec.encoding produces -/
lemma combinedCNF_eq : combinedCNF = propCNFToNatCNF cfg.vertices ((cagesSpec cfg).encoding ++ symBreakCert.toPropCNF) := rfl

/-! ## THE MAIN THEOREM -/

/-- **Cages Theorem for (3,5)-cage, n=8**

    Statement: There does not exist a 3-regular graph of girth ≥ 5 on 8 vertices.
-/
theorem cages3_5_8_no_exists_classical :
    ¬∃ G : SimpleGraph (Fin 8), cagesViolationPropertyClassical cfg G := by
  have hLRAT : LRAT.checkProof lratProofParsed combinedCNF = true := by native_decide
  exact cages_no_exists cfg symBreakCert combinedCNF combinedCNF_eq lratProofParsed hLRAT

/-- Universal formulation: For any graph G on 8 vertices, G cannot be both
    3-regular and have girth ≥ 5. -/
theorem cages3_5_8_no_exists :
    ¬∃ (G : SimpleGraph (Fin 8)) (_ : DecidableRel G.Adj),
      cagesViolationProperty cfg G := by
  have hLRAT : LRAT.checkProof lratProofParsed combinedCNF = true := by native_decide
  exact cages_no_exists_decidable cfg symBreakCert combinedCNF combinedCNF_eq lratProofParsed hLRAT


end Cages3_5_8
