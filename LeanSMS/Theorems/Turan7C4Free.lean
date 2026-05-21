/-
  LeanSMS - C4-Free Turán Theorem for n=7

  THEOREM: There does not exist a C4-free graph on 7 vertices
           with 13 or more edges.
-/

import LeanSMS
import LeanSMS.Theorems.TuranGeneral
import LeanSMS.Verify.TrustModel
import LeanSMS.Parse.SymBreakJSON

open LeanSMS TuranGeneral

namespace Turan7C4Free

/-! ## Configuration -/

/-- C4-free configuration: 7 vertices, cycle size 4, at least 13 edges -/
def cfg : TuranConfig := c4FreeConfig 7 13

-- Verify the configuration
#guard cfg.vertices == 7
#guard cfg.cycleSize == 4
#guard cfg.minEdges == 13

/-! ## Symmetry-Breaking Certificate -/

def symBreakJSON : String := include_str "../../examples/turan_n7_c4_m13/symmetry.json"

def symBreakClausesParsed : List (SymBreakClause cfg.vertices) :=
  match Parse.parseSymBreakJSON cfg.vertices symBreakJSON with
  | .ok clauses => clauses
  | .error _ => []

/-- Symmetry-breaking certificate with automatic verification -/
def symBreakCert : SymBreakCertificate cfg.vertices where
  clauses := symBreakClausesParsed
  all_verified := by native_decide

/-! ## LRAT Proof -/

def lratProofString : String := include_str "../../examples/turan_n7_c4_m13/proof_sms.lrat"

def lratProofParsed : Array Std.Tactic.BVDecide.LRAT.IntAction :=
  match LRAT.parseProof lratProofString.toUTF8 with
  | .ok proof => proof
  | .error _ => #[]

/-! ## Combined CNF -/

/-- The combined CNF (computable version) -/
def combinedCNF : CNF Nat :=
  propCNFToNatCNF cfg.vertices (turanEncoding cfg ++ symBreakCert.toPropCNF)

/-- The combined CNF matches what turanSpec.encoding produces -/
lemma combinedCNF_eq : combinedCNF = propCNFToNatCNF cfg.vertices ((turanSpec cfg).encoding ++ symBreakCert.toPropCNF) := rfl

/-! ## THE MAIN THEOREM -/

/-- **C4-Free Turán Theorem for n=7**

    Statement: There does not exist a C4-free graph on 7 vertices
               with 13 or more edges.

    This is equivalent to: ex(7, C4) ≤ 12

    The known exact value is ex(7, C4) = 12, so this bound is tight.
-/
theorem turan7C4Free_no_exists_classical :
    ¬∃ G : SimpleGraph (Fin 7), turanViolationPropertyClassical cfg G := by
  have hLRAT : LRAT.checkProof lratProofParsed combinedCNF = true := by native_decide
  exact turan_no_exists cfg symBreakCert combinedCNF combinedCNF_eq lratProofParsed hLRAT

/-- No-exists formulation with decidable adjacency (non-classical) -/
theorem turan7C4Free_no_exists :
    ¬∃ (G : SimpleGraph (Fin cfg.vertices)) (_ : DecidableRel G.Adj),
      turanViolationProperty cfg G := by
  have hLRAT : LRAT.checkProof lratProofParsed combinedCNF = true := by native_decide
  exact turan_no_exists_decidable cfg symBreakCert combinedCNF combinedCNF_eq lratProofParsed hLRAT

/-- Corollary: Every C4-free graph on 7 vertices has at most 12 edges. -/
theorem turan7C4Free_max_edges :
    ∀ G : SimpleGraph (Fin cfg.vertices), [DecidableRel G.Adj] →
      Constraint.NoCycleOfLength G 4 →
      edgeCountAssignment cfg.vertices (PropGraph.fromSimpleGraph G).toAssignment < 13 := by
  have hLRAT : LRAT.checkProof lratProofParsed combinedCNF = true := by native_decide
  exact turan_max_edges cfg symBreakCert combinedCNF combinedCNF_eq lratProofParsed hLRAT


end Turan7C4Free
