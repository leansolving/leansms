/-
  LeanSMS - Generalized Cages Theorem Module

  This module provides a parametric framework for proving impossibility results
  about the graph cages problem.

  A (k,g)-cage is the smallest k-regular graph of girth g.
  We prove: no k-regular girth-g graph exists on n vertices (for n below the cage number).

  Example: The (3,5)-cage is the Petersen graph (10 vertices),
  so we can prove no 3-regular girth-5 graph exists on 8 vertices.
-/

import LeanSMS
import LeanSMS.Verify.TrustModel
import LeanSMS.Parse.SymBreakJSON
import LeanSMS.Encode.CagesProof
import LeanSMS.Encode.GirthConstraintsProof
import LeanSMS.Encode.DegreeConstraintsProof
import Mathlib.Combinatorics.SimpleGraph.Finite

open LeanSMS

namespace CagesGeneral

/-! ## Configuration -/

/-- Configuration for a cages impossibility proof.
    Encodes: "No k-regular girth-g graph on n vertices exists" -/
structure CagesConfig where
  /-- Number of vertices -/
  vertices : Nat
  /-- Regularity (degree of each vertex) -/
  regularity : Nat
  /-- Minimum girth -/
  girth : Nat
  /-- Regularity must be at least 1 -/
  hRegularity : regularity ≥ 1 := by decide
  /-- Girth must be at least 3 -/
  hGirth : girth ≥ 3 := by decide
  deriving Repr

/-- Create a CagesConfig -/
def mkConfig (n k g : Nat) (hk : k ≥ 1 := by decide) (hg : g ≥ 3 := by decide) : CagesConfig where
  vertices := n
  regularity := k
  girth := g
  hRegularity := hk
  hGirth := hg

/-! ## Degree instance independence -/

/-- Degree is independent of the DecidableRel instance -/
private lemma degree_irrel {n : Nat} (G : SimpleGraph (Fin n))
    (inst1 inst2 : DecidableRel G.Adj) (v : Fin n) :
    @SimpleGraph.degree _ G v (@SimpleGraph.neighborSetFintype _ G _ inst1 v) =
    @SimpleGraph.degree _ G v (@SimpleGraph.neighborSetFintype _ G _ inst2 v) := by
  unfold SimpleGraph.degree SimpleGraph.neighborFinset
  congr 1; ext w; simp only [Set.mem_toFinset]

/-! ## Property Definitions -/

/-- The cages violation property: k-regular AND girth ≥ g -/
def cagesViolationProperty (cfg : CagesConfig)
    (G : SimpleGraph (Fin cfg.vertices)) [DecidableRel G.Adj] : Prop :=
  (∀ v, G.degree v ≤ cfg.regularity) ∧
  (∀ v, cfg.regularity ≤ G.degree v) ∧
  Constraint.GirthAtLeast G cfg.girth

/-- The classical version of the property (uses Classical.decRel) -/
noncomputable def cagesViolationPropertyClassical (cfg : CagesConfig)
    (G : SimpleGraph (Fin cfg.vertices)) : Prop :=
  @cagesViolationProperty cfg G (Classical.decRel _)

/-- The classical and instance-based properties are equivalent -/
lemma cagesViolationProperty_iff (cfg : CagesConfig)
    (G : SimpleGraph (Fin cfg.vertices)) [DecidableRel G.Adj] :
    cagesViolationPropertyClassical cfg G ↔ cagesViolationProperty cfg G := by
  unfold cagesViolationPropertyClassical cagesViolationProperty
  constructor <;> intro ⟨h1, h2, h3⟩
  · exact ⟨fun v => by rw [← degree_irrel G (Classical.decRel _) inferInstance v]; exact h1 v,
          fun v => by rw [← degree_irrel G (Classical.decRel _) inferInstance v]; exact h2 v, h3⟩
  · exact ⟨fun v => by rw [← degree_irrel G inferInstance (Classical.decRel _) v]; exact h1 v,
          fun v => by rw [← degree_irrel G inferInstance (Classical.decRel _) v]; exact h2 v, h3⟩

/-! ## Encoding -/

/-- The cages encoding -/
def cagesEncoding (cfg : CagesConfig) : CNF (PropVar cfg.vertices) :=
  Encode.encodeCages cfg.vertices cfg.regularity cfg.girth

/-! ## Encoding Specification -/

/-- The encoding specification for the cages violation property -/
noncomputable def cagesSpec (cfg : CagesConfig) : EncodingSpec cfg.vertices where
  property := cagesViolationPropertyClassical cfg
  property_iso_invariant := by
    intro G H e
    unfold cagesViolationPropertyClassical cagesViolationProperty
    haveI instG : DecidableRel G.Adj := Classical.decRel _
    haveI instH : DecidableRel H.Adj := Classical.decRel _
    have degree_eq : ∀ v, G.degree v = H.degree (e v) := fun v => by
      rw [← G.card_neighborSet_eq_degree, ← H.card_neighborSet_eq_degree]
      exact Fintype.card_congr (e.mapNeighborSet v)
    constructor
    · intro ⟨hmax, hmin, hgirth⟩
      refine ⟨?_, ?_, ?_⟩
      · intro v
        have h1 := hmax (e.symm v)
        have h1' : G.degree (e.symm v) ≤ cfg.regularity := by
          rw [← degree_irrel G (Classical.decRel _) instG]; exact h1
        rw [degree_eq] at h1'; rw [e.apply_symm_apply] at h1'
        rw [← degree_irrel H instH (Classical.decRel _)]; exact h1'
      · intro v
        have h1 := hmin (e.symm v)
        have h1' : cfg.regularity ≤ G.degree (e.symm v) := by
          rw [← degree_irrel G (Classical.decRel _) instG]; exact h1
        rw [degree_eq] at h1'; rw [e.apply_symm_apply] at h1'
        rw [← degree_irrel H instH (Classical.decRel _)]; exact h1'
      · exact (Constraint.GirthAtLeast_iso_invariant e cfg.girth).mp hgirth
    · intro ⟨hmax, hmin, hgirth⟩
      refine ⟨?_, ?_, ?_⟩
      · intro v
        have h1 := hmax (e v)
        have h1' : H.degree (e v) ≤ cfg.regularity := by
          rw [← degree_irrel H (Classical.decRel _) instH]; exact h1
        rw [← degree_eq] at h1'
        rw [← degree_irrel G instG (Classical.decRel _)]; exact h1'
      · intro v
        have h1 := hmin (e v)
        have h1' : cfg.regularity ≤ H.degree (e v) := by
          rw [← degree_irrel H (Classical.decRel _) instH]; exact h1
        rw [← degree_eq] at h1'
        rw [← degree_irrel G instG (Classical.decRel _)]; exact h1'
      · exact (Constraint.GirthAtLeast_iso_invariant e cfg.girth).mpr hgirth
  encoding := cagesEncoding cfg
  complete := by
    intro σ hprop
    unfold cagesViolationPropertyClassical cagesViolationProperty at hprop
    obtain ⟨hmaxdeg, hmindeg, hgirth⟩ := hprop
    have hmaxdeg' : ∀ v, @SimpleGraph.degree _ (PropGraph.fromAssignment σ).toSimpleGraph v
        (@SimpleGraph.neighborSetFintype _ _ _ (PropGraph.fromAssignment σ).toSimpleGraph_decidableAdj v)
        ≤ cfg.regularity := by
      intro v
      rw [← degree_irrel _ (Classical.decRel _) (PropGraph.fromAssignment σ).toSimpleGraph_decidableAdj v]
      exact hmaxdeg v
    have hmindeg' : ∀ v, cfg.regularity ≤ @SimpleGraph.degree _ (PropGraph.fromAssignment σ).toSimpleGraph v
        (@SimpleGraph.neighborSetFintype _ _ _ (PropGraph.fromAssignment σ).toSimpleGraph_decidableAdj v) := by
      intro v
      rw [← degree_irrel _ (Classical.decRel _) (PropGraph.fromAssignment σ).toSimpleGraph_decidableAdj v]
      exact hmindeg v
    exact Encode.encodeCages_complete σ hmaxdeg' hmindeg' hgirth

/-! ## Main Theorems -/

/-- Generalized cages impossibility theorem -/
theorem cages_no_violation (cfg : CagesConfig)
    (symBreakCert : SymBreakCertificate cfg.vertices)
    (combinedCNF : CNF Nat)
    (hcombined : combinedCNF = propCNFToNatCNF cfg.vertices
      ((cagesSpec cfg).encoding ++ symBreakCert.toPropCNF))
    (lratProof : Array Std.Tactic.BVDecide.LRAT.IntAction)
    (hLRAT : LRAT.checkProof lratProof combinedCNF = true) :
    ∀ G : SimpleGraph (Fin cfg.vertices), [DecidableRel G.Adj] →
      ¬cagesViolationProperty cfg G := by
  intro G _ hprop
  have hclassical : cagesViolationPropertyClassical cfg G :=
    (cagesViolationProperty_iff cfg G).mpr hprop
  exact trustModel_impossibility cfg.vertices (cagesSpec cfg) symBreakCert combinedCNF hcombined
    lratProof hLRAT G hclassical

/-- Alternative formulation: There does not exist a graph satisfying the violation property -/
theorem cages_no_exists (cfg : CagesConfig)
    (symBreakCert : SymBreakCertificate cfg.vertices)
    (combinedCNF : CNF Nat)
    (hcombined : combinedCNF = propCNFToNatCNF cfg.vertices
      ((cagesSpec cfg).encoding ++ symBreakCert.toPropCNF))
    (lratProof : Array Std.Tactic.BVDecide.LRAT.IntAction)
    (hLRAT : LRAT.checkProof lratProof combinedCNF = true) :
    ¬∃ G : SimpleGraph (Fin cfg.vertices), cagesViolationPropertyClassical cfg G := by
  intro ⟨G, hG⟩
  haveI : DecidableRel G.Adj := Classical.decRel _
  have hprop : cagesViolationProperty cfg G := (cagesViolationProperty_iff cfg G).mp hG
  exact cages_no_violation cfg symBreakCert combinedCNF hcombined lratProof hLRAT G hprop

/-- No-exists formulation with decidable adjacency (non-classical) -/
theorem cages_no_exists_decidable (cfg : CagesConfig)
    (symBreakCert : SymBreakCertificate cfg.vertices)
    (combinedCNF : CNF Nat)
    (hcombined : combinedCNF = propCNFToNatCNF cfg.vertices
      ((cagesSpec cfg).encoding ++ symBreakCert.toPropCNF))
    (lratProof : Array Std.Tactic.BVDecide.LRAT.IntAction)
    (hLRAT : LRAT.checkProof lratProof combinedCNF = true) :
    ¬∃ (G : SimpleGraph (Fin cfg.vertices)) (_ : DecidableRel G.Adj),
      cagesViolationProperty cfg G := by
  intro ⟨G, inst, hG⟩
  exact @cages_no_violation cfg symBreakCert combinedCNF hcombined lratProof hLRAT G inst hG

end CagesGeneral
