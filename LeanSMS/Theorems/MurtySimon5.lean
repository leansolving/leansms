/-
  LeanSMS - Murty-Simon Theorem for n=5

  THEOREM: There does not exist a D2C non-bipartite graph on 5 vertices
           with 6 or more edges.
-/

import LeanSMS
import LeanSMS.Theorems.MurtySimonGeneral
import LeanSMS.Verify.TrustModel
import LeanSMS.Parse.SymBreakJSON

open LeanSMS MurtySimonGeneral

namespace MurtySimon5

/-! ## Configuration -/

/-- Configuration: 5 vertices -/
def cfg : MurtySimonConfig := mkConfig 5

-- Verify the configuration
#guard cfg.vertices == 5
#guard edgeThreshold cfg == 6  -- floor(25/4) = 6

/-! ## Symmetry-Breaking Certificate -/

def symBreakJSON : String := include_str "../../examples/murty_simon_n5/symmetry.json"

def symBreakClausesParsed : List (SymBreakClause cfg.vertices) :=
  match Parse.parseSymBreakJSON cfg.vertices symBreakJSON with
  | .ok clauses => clauses
  | .error _ => []

/-- Symmetry-breaking certificate with automatic verification -/
def symBreakCert : SymBreakCertificate cfg.vertices where
  clauses := symBreakClausesParsed
  all_verified := by native_decide

/-! ## LRAT Proof -/

def lratProofString : String := include_str "../../examples/murty_simon_n5/proof_sms.lrat"

def lratProofParsed : Array Std.Tactic.BVDecide.LRAT.IntAction :=
  match LRAT.parseProof lratProofString.toUTF8 with
  | .ok proof => proof
  | .error _ => #[]

/-! ## Combined CNF -/

/-- The combined CNF (computable version) -/
def combinedCNF : CNF Nat :=
  propCNFToNatCNF cfg.vertices (murtySimonEncoding cfg ++ symBreakCert.toPropCNF)

/-- The combined CNF matches what murtySimonSpec.encoding produces -/
lemma combinedCNF_eq : combinedCNF = propCNFToNatCNF cfg.vertices ((murtySimonSpec cfg).encoding ++ symBreakCert.toPropCNF) := rfl

/-! ## THE MAIN THEOREM -/

/-- **Murty-Simon Theorem for n=5**

    Statement: There does not exist a D2C non-bipartite graph on 5 vertices
               with 6 or more edges.

    The Murty-Simon conjecture states ex_D2C(n) ≤ floor(n²/4) for non-bipartite
    D2C graphs. For n=5, this means ≤ 6 edges.
-/
theorem murtySimon5_no_exists_classical :
    ¬∃ G : SimpleGraph (Fin 5), murtySimonViolationPropertyClassical cfg G := by
  have hLRAT : LRAT.checkProof lratProofParsed combinedCNF = true := by native_decide
  exact murtySimon_no_exists cfg symBreakCert combinedCNF combinedCNF_eq lratProofParsed hLRAT

/-- No-exists formulation with decidable adjacency (non-classical) -/
theorem murtySimon5_no_exists :
    ¬∃ (G : SimpleGraph (Fin cfg.vertices)) (_ : DecidableRel G.Adj),
      murtySimonViolationProperty cfg G := by
  have hLRAT : LRAT.checkProof lratProofParsed combinedCNF = true := by native_decide
  exact murtySimon_no_exists_decidable cfg symBreakCert combinedCNF combinedCNF_eq lratProofParsed hLRAT

/-- Corollary: Every D2C non-bipartite graph on 5 vertices has at most 5 edges. -/
theorem murtySimon5_max_edges :
    ∀ G : SimpleGraph (Fin cfg.vertices), [DecidableRel G.Adj] →
      Encode.IsDiameter2Critical G →
      Encode.IsNonBipartite G →
      edgeCountAssignment cfg.vertices (PropGraph.fromSimpleGraph G).toAssignment < 6 := by
  have hLRAT : LRAT.checkProof lratProofParsed combinedCNF = true := by native_decide
  exact murtySimon_max_edges cfg symBreakCert combinedCNF combinedCNF_eq lratProofParsed hLRAT


end MurtySimon5
