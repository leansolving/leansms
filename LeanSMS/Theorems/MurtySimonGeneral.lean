/-
  LeanSMS - Generalized Murty-Simon Theorem Module

  This module provides a parametric framework for proving Murty-Simon impossibility
  results about diameter-2-critical non-bipartite graphs.

  Background: Murty-Simon Conjecture
  - Every D2C (diameter-2-critical) graph on n vertices has at most ⌊n²/4⌋ edges
  - A graph is D2C if it has diameter 2 and removing any edge increases the diameter
  - The conjecture excludes bipartite graphs (which can achieve the bound trivially)
  - Proven for n ≤ 24-26 (Fan 1987), and for huge n (Füredi 1992)

  This framework encodes the search for counterexamples:
  - D2C graph
  - Non-bipartite (second neighborhood of vertex 0 has an edge)
  - At least ⌊n²/4⌋ edges

  If SMS proves UNSAT, then no such counterexample exists for that n.
-/

import LeanSMS
import LeanSMS.Core.Constraint
import LeanSMS.Verify.TrustModel
import LeanSMS.Parse.SymBreakJSON
import LeanSMS.Encode.MurtySimon
import LeanSMS.Encode.MurtySimonProof
import Mathlib.Combinatorics.SimpleGraph.Finite

open LeanSMS

namespace MurtySimonGeneral

/-! ## Configuration -/

/-- Configuration for a Murty-Simon impossibility proof.
    Encodes: "No D2C non-bipartite graph on n vertices has >= ⌊n²/4⌋ edges" -/
structure MurtySimonConfig where
  /-- Number of vertices -/
  vertices : Nat
  /-- Vertices must be > 2 for meaningful D2C graphs -/
  hVertices : vertices > 2 := by decide
  deriving Repr

/-- Edge threshold for Murty-Simon: ⌊n²/4⌋ -/
def edgeThreshold (cfg : MurtySimonConfig) : Nat := cfg.vertices * cfg.vertices / 4

/-! ## Edge Counting -/

/-- All edge variables for n vertices -/
def allEdgeVars (n : Nat) : List (PropVar n) :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter (i.val < ·.val)).filterMap fun j =>
      if h : i.val < j.val then some (PropVar.edge i j h) else none

/-- All edge vars are indeed edge variables (by construction) -/
lemma allEdgeVars_are_edges (n : Nat) : ∀ v ∈ allEdgeVars n, ∃ i j h, v = PropVar.edge i j h := by
  intro v hv
  match v with
  | .edge i j h => exact ⟨i, j, h, rfl⟩
  | .aux _ => simp_all [allEdgeVars]

/-- Helper: edge variable membership in allEdgeVars -/
lemma edge_mem_allEdgeVars (n : Nat) (i j : Fin n) (h : i < j) :
    PropVar.edge i j h ∈ allEdgeVars n := by
  simp only [allEdgeVars, List.mem_flatMap, List.mem_filterMap, List.mem_filter]
  refine ⟨i, List.mem_finRange i, j, ?_, ?_⟩
  · exact ⟨List.mem_finRange j, by simp only [decide_eq_true_eq]; exact h⟩
  · simp [h]

/-- Count true edge variables in an assignment -/
def edgeCountAssignment (n : Nat) (σ : Assignment n) : Nat :=
  ((allEdgeVars n).map σ).countP id

/-! ## Edge Count Lemmas -/

/-- Round-trip through SimpleGraph preserves edge variable values -/
lemma roundtrip_edge (n : Nat) (σ : Assignment n) (i j : Fin n) (h : i < j) :
    (PropGraph.fromSimpleGraph (PropGraph.fromAssignment σ).toSimpleGraph).toAssignment (.edge i j h)
    = σ (.edge i j h) := by
  simp only [PropGraph.toAssignment, PropGraph.fromSimpleGraph, PropGraph.toSimpleGraph,
             PropGraph.fromAssignment, h, ↓reduceDIte]
  cases hσ : σ (.edge i j h) <;> simp

/-- Edge count is preserved through the round-trip -/
lemma edgeCount_roundtrip_eq (n : Nat) (σ : Assignment n) :
    ((allEdgeVars n).map (PropGraph.fromSimpleGraph (PropGraph.fromAssignment σ).toSimpleGraph).toAssignment).countP id
    = ((allEdgeVars n).map σ).countP id := by
  have heq : (allEdgeVars n).map (PropGraph.fromSimpleGraph (PropGraph.fromAssignment σ).toSimpleGraph).toAssignment
           = (allEdgeVars n).map σ := by
    apply List.map_congr_left
    intro v hv
    obtain ⟨i, j, hij, rfl⟩ := allEdgeVars_are_edges n v hv
    exact roundtrip_edge n σ i j hij
  rw [heq]

/-- PropGraph.fromSimpleGraph gives the same result regardless of DecidableRel instance -/
lemma fromSimpleGraph_eq (n : Nat) (G : SimpleGraph (Fin n))
    [inst1 : DecidableRel G.Adj] [inst2 : DecidableRel G.Adj] :
    @PropGraph.fromSimpleGraph n G inst1 = @PropGraph.fromSimpleGraph n G inst2 := by
  ext i j
  simp only [PropGraph.fromSimpleGraph]
  rw [@decide_eq_decide (G.Adj i j) (G.Adj i j) (inst1 i j) (inst2 i j)]

/-- The cardinality of ordered edge pairs equals edgeFinset.card -/
lemma orderedEdgePairs_card_eq_edgeFinset_card (n : Nat) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2)).card =
    G.edgeFinset.card := by
  apply Finset.card_bij (fun p _ => Sym2.mk p)
  · intro p hp
    rw [Finset.mem_filter] at hp
    rw [SimpleGraph.mem_edgeFinset]
    exact hp.2.2
  · intro p1 hp1 p2 hp2 heq
    rw [Finset.mem_filter] at hp1 hp2
    rw [Sym2.mk_eq_mk_iff] at heq
    cases heq with
    | inl h => exact h
    | inr h =>
      obtain ⟨rfl, rfl⟩ := h
      exact absurd hp1.2.1 (Nat.lt_asymm hp2.2.1)
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    refine Sym2.ind ?_ e he
    intro a b he
    by_cases hab : a < b
    · refine ⟨(a, b), ?_, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hab, he⟩
    · push_neg at hab
      have hne : a ≠ b := fun h => by subst h; exact G.loopless a he
      have hba : b < a := lt_of_le_of_ne hab (Ne.symm hne)
      refine ⟨(b, a), ?_, Sym2.eq_swap⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hba, G.symm he⟩

/-- Helper: countP on the inner filterMap equals counting adjacent pairs -/
private lemma inner_countP_eq (n : Nat) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i : Fin n) :
    (((List.finRange n).filter (i.val < ·.val)).filterMap fun j =>
        if h : i.val < j.val then some (PropVar.edge i j h) else none).countP
          (PropGraph.fromSimpleGraph G).toAssignment =
    ((List.finRange n).filter (fun j => i < j ∧ G.Adj i j)).length := by
  rw [List.countP_filterMap, List.countP_eq_length_filter]
  rw [List.filter_filter]
  apply congrArg List.length
  apply List.filter_congr
  intro j _
  by_cases hij : i.val < j.val
  · simp only [hij, ↓reduceDIte, Option.map_some, Option.getD_some, Fin.lt_iff_val_lt_val]
    simp only [PropGraph.toAssignment, PropGraph.fromSimpleGraph]
    simp only [decide_true, Bool.and_true, true_and]
  · simp only [hij, ↓reduceDIte, Option.map_none, Option.getD_none, Bool.false_and,
               Fin.lt_iff_val_lt_val, false_and, decide_false]

/-- Helper: sum of inner counts over all i equals finset card -/
private lemma sum_inner_eq_card (n : Nat) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ((List.finRange n).map fun i =>
      ((List.finRange n).filter (fun j => i < j ∧ G.Adj i j)).length).sum =
    (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2)).card := by
  rw [← List.sum_toFinset _ (List.nodup_finRange n)]
  simp only [List.toFinset_finRange]
  have hinner : ∀ i : Fin n, ((List.finRange n).filter (fun j => i < j ∧ G.Adj i j)).length =
    (Finset.univ.filter (fun j : Fin n => i < j ∧ G.Adj i j)).card := by
    intro i
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
    congr 1
    ext j
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
               Finset.mem_filter, Finset.mem_univ, decide_eq_true_eq]
  simp_rw [hinner, Finset.card_filter]
  have h := @Finset.sum_product' (Fin n) ℕ (Fin n) _ Finset.univ Finset.univ
    (fun i j => if i < j ∧ G.Adj i j then 1 else 0)
  simp only [Finset.univ_product_univ] at h
  rw [← h]

/-- The edge count via allEdgeVars equals the Mathlib edgeFinset cardinality -/
lemma edgeCountAssignment_eq_edgeFinset_card (n : Nat) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    edgeCountAssignment n (PropGraph.fromSimpleGraph G).toAssignment = G.edgeFinset.card := by
  have hbij := orderedEdgePairs_card_eq_edgeFinset_card n G
  calc edgeCountAssignment n (PropGraph.fromSimpleGraph G).toAssignment
      = (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2)).card := by
        unfold edgeCountAssignment
        rw [List.countP_map]
        simp only [Function.id_comp]
        unfold allEdgeVars
        rw [List.countP_flatMap]
        have heq : (List.finRange n).map (List.countP (PropGraph.fromSimpleGraph G).toAssignment ∘
            fun i => ((List.finRange n).filter (i.val < ·.val)).filterMap fun j =>
              if h : i.val < j.val then some (PropVar.edge i j h) else none) =
            (List.finRange n).map (fun i =>
              ((List.finRange n).filter (fun j => i < j ∧ G.Adj i j)).length) := by
          apply List.map_congr_left
          intro i _
          exact inner_countP_eq n G i
        rw [heq]
        exact sum_inner_eq_card n G
    _ = G.edgeFinset.card := hbij

/-- Edge count is preserved under graph isomorphism -/
lemma edgeCountAssignment_iso_invariant (n : Nat) (G H : SimpleGraph (Fin n)) (e : G ≃g H) :
    edgeCountAssignment n (@PropGraph.fromSimpleGraph _ G (Classical.decRel _)).toAssignment =
    edgeCountAssignment n (@PropGraph.fromSimpleGraph _ H (Classical.decRel _)).toAssignment := by
  haveI : DecidableRel G.Adj := Classical.decRel _
  haveI : DecidableRel H.Adj := Classical.decRel _
  have heqG := fromSimpleGraph_eq n (inst1 := Classical.decRel _) (inst2 := inferInstance) G
  have heqH := fromSimpleGraph_eq n (inst1 := Classical.decRel _) (inst2 := inferInstance) H
  simp only [heqG, heqH]
  rw [edgeCountAssignment_eq_edgeFinset_card n G, edgeCountAssignment_eq_edgeFinset_card n H]
  exact e.card_edgeFinset_eq

/-! ## Isomorphism Invariance of D2C Properties

These lemmas are re-exported from `LeanSMS.Core.Constraint` where they are fully proven.
The Encode.* definitions are abbrevs to the Constraint.* definitions. -/

/-- IsDiameter2 is preserved under graph isomorphism -/
abbrev IsDiameter2_iso_invariant := @Constraint.IsDiameter2_iso_invariant

/-- IsDiameter2Critical is preserved under graph isomorphism -/
abbrev IsDiameter2Critical_iso_invariant := @Constraint.IsDiameter2Critical_iso_invariant

/-- HasNonBipartiteWitness is preserved under graph isomorphism -/
abbrev HasNonBipartiteWitness_iso_invariant := @Constraint.HasNonBipartiteWitness_iso_invariant

/-- IsNonBipartite is preserved under graph isomorphism (existential version) -/
abbrev IsNonBipartite_iso_invariant := @Constraint.IsNonBipartite_iso_invariant

/-! ## Property Definitions -/

/-- The Murty-Simon violation property: D2C ∧ non-bipartite ∧ ≥⌊n²/4⌋ edges

    This is what we search for counterexamples to the conjecture.
    If this property is unsatisfiable, the conjecture holds for n vertices. -/
def murtySimonViolationProperty (cfg : MurtySimonConfig)
    (G : SimpleGraph (Fin cfg.vertices)) [DecidableRel G.Adj] : Prop :=
  Constraint.IsDiameter2Critical G ∧
  Constraint.IsNonBipartite G ∧
  edgeCountAssignment cfg.vertices (PropGraph.fromSimpleGraph G).toAssignment >= edgeThreshold cfg

/-- The classical version of the property (uses Classical.decRel).
    This has the right type for EncodingSpec.property. -/
noncomputable def murtySimonViolationPropertyClassical (cfg : MurtySimonConfig)
    (G : SimpleGraph (Fin cfg.vertices)) : Prop :=
  @murtySimonViolationProperty cfg G (Classical.decRel _)

/-- The classical and instance-based properties are equivalent -/
lemma murtySimonViolationProperty_iff (cfg : MurtySimonConfig)
    (G : SimpleGraph (Fin cfg.vertices)) [DecidableRel G.Adj] :
    murtySimonViolationPropertyClassical cfg G ↔ murtySimonViolationProperty cfg G := by
  unfold murtySimonViolationPropertyClassical murtySimonViolationProperty
  constructor <;> intro ⟨h1, h2, h3⟩
  · have heq := fromSimpleGraph_eq cfg.vertices (inst1 := Classical.decRel _) (inst2 := inferInstance) G
    rw [heq] at h3
    exact ⟨h1, h2, h3⟩
  · have heq := fromSimpleGraph_eq cfg.vertices (inst1 := inferInstance) (inst2 := Classical.decRel _) G
    rw [heq] at h3
    exact ⟨h1, h2, h3⟩

/-! ## Encoding -/

/-- The Murty-Simon encoding -/
def murtySimonEncoding (cfg : MurtySimonConfig) : CNF (PropVar cfg.vertices) :=
  (Encode.encodeMurtySimon cfg.vertices).1

/-! ## Encoding Specification -/

/-- The encoding specification for the Murty-Simon violation property.
    The property (D2C ∧ non-bipartite ∧ ≥⌊n²/4⌋ edges) is isomorphism-invariant. -/
noncomputable def murtySimonSpec (cfg : MurtySimonConfig) : EncodingSpec cfg.vertices where
  property := murtySimonViolationPropertyClassical cfg
  property_iso_invariant := by
    intro G H e
    unfold murtySimonViolationPropertyClassical murtySimonViolationProperty
    constructor
    · intro ⟨hD2C, hNonBip, hEdges⟩
      refine ⟨IsDiameter2Critical_iso_invariant e |>.mp hD2C, ?_, ?_⟩
      · exact IsNonBipartite_iso_invariant e |>.mp hNonBip
      · rw [← edgeCountAssignment_iso_invariant cfg.vertices G H e]; exact hEdges
    · intro ⟨hD2C, hNonBip, hEdges⟩
      refine ⟨IsDiameter2Critical_iso_invariant e |>.mpr hD2C, ?_, ?_⟩
      · exact IsNonBipartite_iso_invariant e |>.mpr hNonBip
      · rw [← edgeCountAssignment_iso_invariant cfg.vertices H G e.symm]; exact hEdges
  encoding := murtySimonEncoding cfg
  complete := by
    intro σ hprop
    unfold murtySimonViolationPropertyClassical murtySimonViolationProperty at hprop
    obtain ⟨hD2C, hNonBip, hEdges⟩ := hprop
    -- Use the completeness theorem from MurtySimonProof
    have hn : 2 < cfg.vertices := cfg.hVertices
    -- Convert edge count from edgeCountAssignment to Encode.edgeCount
    -- Both count edges in the same graph via edgeFinset.card
    have hEdges' : Encode.edgeCount (PropGraph.fromAssignment σ).toSimpleGraph >= cfg.vertices * cfg.vertices / 4 := by
      -- edgeCountAssignment via PropGraph round-trip equals edgeFinset.card
      -- and Encode.edgeCount (= EdgeCount) also equals edgeFinset.card
      have h1 : edgeCountAssignment cfg.vertices
          (PropGraph.fromSimpleGraph (PropGraph.fromAssignment σ).toSimpleGraph).toAssignment =
          (PropGraph.fromAssignment σ).toSimpleGraph.edgeFinset.card :=
        Constraint.edgeCountAssignment_eq_edgeFinset_card cfg.vertices _
      have h2 : Encode.edgeCount (PropGraph.fromAssignment σ).toSimpleGraph =
          (PropGraph.fromAssignment σ).toSimpleGraph.edgeFinset.card :=
        Constraint.EdgeCount_eq_edgeFinset_card
      -- Handle DecidableRel instance difference
      have heq := fromSimpleGraph_eq cfg.vertices (PropGraph.fromAssignment σ).toSimpleGraph
        (inst1 := Classical.decRel _)
        (inst2 := (PropGraph.fromAssignment σ).toSimpleGraph_decidableAdj)
      simp only [heq] at hEdges
      unfold edgeThreshold at hEdges
      -- Now use the equalities to connect hEdges to the goal
      calc Encode.edgeCount (PropGraph.fromAssignment σ).toSimpleGraph
          = (PropGraph.fromAssignment σ).toSimpleGraph.edgeFinset.card := h2
        _ = edgeCountAssignment cfg.vertices
              (PropGraph.fromSimpleGraph (PropGraph.fromAssignment σ).toSimpleGraph).toAssignment := h1.symm
        _ >= cfg.vertices * cfg.vertices / 4 := hEdges
    exact Encode.encodeMurtySimon_complete hn σ hD2C hNonBip hEdges'

/-! ## Main Theorems -/

/-- Generalized Murty-Simon impossibility theorem.

    Given:
    - cfg: MurtySimonConfig specifying n vertices
    - symBreakCert: verified symmetry-breaking certificate
    - combinedCNF: the Nat-indexed CNF matching encoding + symbreak
    - lratProof: LRAT proof certifying UNSAT
    - hLRAT: proof that LRAT verification passes

    Proves: No graph G on n vertices satisfies all of:
    1. G is diameter-2-critical
    2. G has a non-bipartite witness at vertex 0
    3. G has at least ⌊n²/4⌋ edges -/
theorem murtySimon_no_violation (cfg : MurtySimonConfig)
    (symBreakCert : SymBreakCertificate cfg.vertices)
    (combinedCNF : CNF Nat)
    (hcombined : combinedCNF = propCNFToNatCNF cfg.vertices
      ((murtySimonSpec cfg).encoding ++ symBreakCert.toPropCNF))
    (lratProof : Array Std.Tactic.BVDecide.LRAT.IntAction)
    (hLRAT : LRAT.checkProof lratProof combinedCNF = true) :
    ∀ G : SimpleGraph (Fin cfg.vertices), [DecidableRel G.Adj] →
      ¬murtySimonViolationProperty cfg G := by
  intro G _ hprop
  have hclassical : murtySimonViolationPropertyClassical cfg G :=
    (murtySimonViolationProperty_iff cfg G).mpr hprop
  exact trustModel_impossibility cfg.vertices (murtySimonSpec cfg) symBreakCert combinedCNF hcombined
    lratProof hLRAT G hclassical

/-- Alternative formulation: There does not exist a graph satisfying the violation property. -/
theorem murtySimon_no_exists (cfg : MurtySimonConfig)
    (symBreakCert : SymBreakCertificate cfg.vertices)
    (combinedCNF : CNF Nat)
    (hcombined : combinedCNF = propCNFToNatCNF cfg.vertices
      ((murtySimonSpec cfg).encoding ++ symBreakCert.toPropCNF))
    (lratProof : Array Std.Tactic.BVDecide.LRAT.IntAction)
    (hLRAT : LRAT.checkProof lratProof combinedCNF = true) :
    ¬∃ G : SimpleGraph (Fin cfg.vertices), murtySimonViolationPropertyClassical cfg G := by
  intro ⟨G, hG⟩
  haveI : DecidableRel G.Adj := Classical.decRel _
  have hprop : murtySimonViolationProperty cfg G := (murtySimonViolationProperty_iff cfg G).mp hG
  exact murtySimon_no_violation cfg symBreakCert combinedCNF hcombined lratProof hLRAT G hprop

/-- Corollary: Every D2C non-bipartite graph on n vertices has fewer than ⌊n²/4⌋ edges. -/
theorem murtySimon_max_edges (cfg : MurtySimonConfig)
    (symBreakCert : SymBreakCertificate cfg.vertices)
    (combinedCNF : CNF Nat)
    (hcombined : combinedCNF = propCNFToNatCNF cfg.vertices
      ((murtySimonSpec cfg).encoding ++ symBreakCert.toPropCNF))
    (lratProof : Array Std.Tactic.BVDecide.LRAT.IntAction)
    (hLRAT : LRAT.checkProof lratProof combinedCNF = true) :
    ∀ G : SimpleGraph (Fin cfg.vertices), [DecidableRel G.Adj] →
      Encode.IsDiameter2Critical G →
      Encode.IsNonBipartite G →
      edgeCountAssignment cfg.vertices (PropGraph.fromSimpleGraph G).toAssignment < edgeThreshold cfg := by
  intro G _ hD2C hNonBip
  by_contra h
  push_neg at h
  have hprop : murtySimonViolationProperty cfg G := ⟨hD2C, hNonBip, h⟩
  exact murtySimon_no_violation cfg symBreakCert combinedCNF hcombined lratProof hLRAT G hprop

/-! ## Configuration Helpers -/

/-- Create a configuration for n vertices -/
def mkConfig (n : Nat) (hn : n > 2 := by decide) : MurtySimonConfig where
  vertices := n
  hVertices := hn

/-- No-exists formulation with decidable adjacency (non-classical) -/
theorem murtySimon_no_exists_decidable (cfg : MurtySimonConfig)
    (symBreakCert : SymBreakCertificate cfg.vertices)
    (combinedCNF : CNF Nat)
    (hcombined : combinedCNF = propCNFToNatCNF cfg.vertices
      ((murtySimonSpec cfg).encoding ++ symBreakCert.toPropCNF))
    (lratProof : Array Std.Tactic.BVDecide.LRAT.IntAction)
    (hLRAT : LRAT.checkProof lratProof combinedCNF = true) :
    ¬∃ (G : SimpleGraph (Fin cfg.vertices)) (_ : DecidableRel G.Adj),
      murtySimonViolationProperty cfg G := by
  intro ⟨G, inst, hG⟩
  exact @murtySimon_no_violation cfg symBreakCert combinedCNF hcombined lratProof hLRAT G inst hG

end MurtySimonGeneral
