/-
  LeanSMS - Generalized Turán Theorem Module

  This module provides a parametric framework for proving Turán-type impossibility
  results about Ck-free graphs with minimum edge counts.

  The framework supports arbitrary:
  - n: number of vertices
  - k: cycle size to forbid (k >= 3)
  - m: minimum edges threshold (violation proves impossibility)

  Background: Turán Numbers
  - ex(n, H) = max edges in n-vertex H-free graph
  - For odd k (k=3,5,7...): ex(n, Ck) = floor(n²/4) for large n
  - For even k (k=4,6,8...): ex(n, Ck) = Theta(n^{1+1/l}) where k=2l

  Examples:
  - ex(7, C3) = 12 (triangle-free)
  - ex(7, C4) = 9 (C4-free)
  - ex(7, C5) = 12 (C5-free)
-/

import LeanSMS
import LeanSMS.Verify.TrustModel
import LeanSMS.Parse.SymBreakJSON
import LeanSMS.Encode.GirthConstraintsProof
import LeanSMS.Encode.SequentialCounterProof
import Mathlib.Combinatorics.SimpleGraph.Finite

open LeanSMS

namespace TuranGeneral

/-! ## Configuration -/

/-- Configuration for a Turán-type impossibility proof.
    Encodes: "No Ck-free graph on n vertices has >= m edges" -/
structure TuranConfig where
  /-- Number of vertices -/
  vertices : Nat
  /-- Cycle size to forbid (k >= 3) -/
  cycleSize : Nat
  /-- Minimum edges threshold (violation threshold) -/
  minEdges : Nat
  /-- Cycle size must be at least 3 -/
  hCycleSize : cycleSize >= 3 := by decide
  deriving Repr

/-! ## Edge Variables -/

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

/-! ## Edge Counting -/

/-- Count true edge variables in an assignment -/
def edgeCountAssignment (n : Nat) (σ : Assignment n) : Nat :=
  ((allEdgeVars n).map σ).countP id

/-! ## Ck-Free Encoding Edge-Only Lemma -/

/-- A single forbidCycleClause evaluates the same for edge-agreeing assignments.
    This is because forbidCycleClause only contains edge literals. -/
lemma forbidCycleClause_eval_agreeOnEdges {n : Nat} (cycle : List (Fin n))
    (σ₁ σ₂ : Assignment n) (h : Assignment.agreeOnEdges σ₁ σ₂) :
    Clause.eval σ₁ (Encode.forbidCycleClause cycle) =
    Clause.eval σ₂ (Encode.forbidCycleClause cycle) := by
  unfold Clause.eval Encode.forbidCycleClause
  -- The clause is a filterMap over cycle edges, each producing an edge literal
  -- We show each literal evaluates the same under σ₁ and σ₂
  have hlit_eq : ∀ lit ∈ (Encode.cycleEdges cycle).filterMap (fun e =>
      let (i, j) := Encode.normalizeEdge e
      if h : i < j then some (Literal.neg (PropVar.edge i j h)) else none),
      Literal.eval σ₁ lit = Literal.eval σ₂ lit := by
    intro lit hlit
    simp only [List.mem_filterMap] at hlit
    obtain ⟨e, _, heq⟩ := hlit
    -- normalizeEdge ensures i.val < j.val or swaps
    set ne := Encode.normalizeEdge e with hne_def
    -- If `if h : ne.1 < ne.2 then some ... else none` produces `some lit`, then ne.1 < ne.2
    split_ifs at heq with hne
    simp only [Option.some.injEq] at heq
    rw [← heq]
    simp only [Literal.eval, Literal.neg]
    -- ne = normalizeEdge e, and ne.1 < ne.2
    -- normalizeEdge either returns e (if e.1 < e.2) or (e.2, e.1) (otherwise)
    unfold Encode.normalizeEdge at hne_def
    split_ifs at hne_def with he
    · -- e.1 < e.2, so ne = e
      simp only [hne_def]
      rw [h e.1 e.2 he]
    · -- e.1 >= e.2, so ne = (e.2, e.1)
      -- With ne = (e.2, e.1), we have ne.1 = e.2 and ne.2 = e.1
      -- So hne : ne.1 < ne.2 means e.2 < e.1
      simp only [hne_def] at hne ⊢
      rw [h e.2 e.1 hne]
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor
  · intro ⟨lit, hmem, heval⟩
    exact ⟨lit, hmem, (hlit_eq lit hmem).symm ▸ heval⟩
  · intro ⟨lit, hmem, heval⟩
    exact ⟨lit, hmem, (hlit_eq lit hmem) ▸ heval⟩

/-- The Ck-free encoding evaluates the same for edge-agreeing assignments -/
lemma encodeCkFree_eval_agreeOnEdges {n k : Nat} (σ₁ σ₂ : Assignment n)
    (h : Assignment.agreeOnEdges σ₁ σ₂) :
    CNF.eval σ₁ (Encode.encodeCkFree n k) = CNF.eval σ₂ (Encode.encodeCkFree n k) := by
  unfold CNF.eval Encode.encodeCkFree
  split_ifs with hk
  · rfl
  · simp only [List.all_map]
    congr 1
    funext cycle
    exact forbidCycleClause_eval_agreeOnEdges cycle σ₁ σ₂ h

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

/-- Assignment value for edge variable equals decide of adjacency -/
lemma fromSimpleGraph_toAssignment_edge (n : Nat) (G : SimpleGraph (Fin n)) (i j : Fin n) (h : i < j) :
    (@PropGraph.fromSimpleGraph _ G (Classical.decRel _)).toAssignment (.edge i j h) =
    @decide (G.Adj i j) (Classical.decRel G.Adj i j) := by
  simp only [PropGraph.toAssignment, PropGraph.fromSimpleGraph]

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
  · -- Case i < j: goal is (decide (G.Adj i j) && decide True) = decide (True ∧ G.Adj i j)
    simp only [hij, ↓reduceDIte, Option.map_some, Option.getD_some, Fin.lt_iff_val_lt_val]
    simp only [PropGraph.toAssignment, PropGraph.fromSimpleGraph]
    simp only [decide_true, Bool.and_true, true_and]
  · -- Case i >= j
    simp only [hij, ↓reduceDIte, Option.map_none, Option.getD_none, Bool.false_and,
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

/-- The edge count via allEdgeVars equals the Mathlib edgeFinset cardinality.
    This is the key lemma connecting our definition to Mathlib's. -/
lemma edgeCountAssignment_eq_edgeFinset_card (n : Nat) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    edgeCountAssignment n (PropGraph.fromSimpleGraph G).toAssignment = G.edgeFinset.card := by
  have hbij := orderedEdgePairs_card_eq_edgeFinset_card n G
  calc edgeCountAssignment n (PropGraph.fromSimpleGraph G).toAssignment
      = (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2)).card := by
        -- Step 1: Unfold edgeCountAssignment and use countP_map
        unfold edgeCountAssignment
        rw [List.countP_map]
        -- Simplify id ∘ σ to σ
        simp only [Function.id_comp]
        -- Step 2: Use countP_flatMap to decompose into sum over i
        unfold allEdgeVars
        rw [List.countP_flatMap]
        -- Step 3: Simplify each inner countP using inner_countP_eq
        have heq : (List.finRange n).map (List.countP (PropGraph.fromSimpleGraph G).toAssignment ∘
            fun i => ((List.finRange n).filter (i.val < ·.val)).filterMap fun j =>
              if h : i.val < j.val then some (PropVar.edge i j h) else none) =
            (List.finRange n).map (fun i =>
              ((List.finRange n).filter (fun j => i < j ∧ G.Adj i j)).length) := by
          apply List.map_congr_left
          intro i _
          exact inner_countP_eq n G i
        rw [heq]
        -- Step 4: Use sum_inner_eq_card to relate to finset card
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

/-! ## Property Definitions -/

/-- The Turán violation property: Ck-free AND has at least m edges -/
def turanViolationProperty (cfg : TuranConfig)
    (G : SimpleGraph (Fin cfg.vertices)) [DecidableRel G.Adj] : Prop :=
  Constraint.NoCycleOfLength G cfg.cycleSize ∧
  edgeCountAssignment cfg.vertices (PropGraph.fromSimpleGraph G).toAssignment >= cfg.minEdges

/-- The classical version of the property (uses Classical.decRel).
    This has the right type for EncodingSpec.property. -/
noncomputable def turanViolationPropertyClassical (cfg : TuranConfig)
    (G : SimpleGraph (Fin cfg.vertices)) : Prop :=
  @turanViolationProperty cfg G (Classical.decRel _)

/-- The classical and instance-based properties are equivalent -/
lemma turanViolationProperty_iff (cfg : TuranConfig)
    (G : SimpleGraph (Fin cfg.vertices)) [DecidableRel G.Adj] :
    turanViolationPropertyClassical cfg G ↔ turanViolationProperty cfg G := by
  unfold turanViolationPropertyClassical turanViolationProperty
  constructor <;> intro ⟨h1, h2⟩
  · have heq := fromSimpleGraph_eq cfg.vertices (inst1 := Classical.decRel _) (inst2 := inferInstance) G
    rw [heq] at h2
    exact ⟨h1, h2⟩
  · have heq := fromSimpleGraph_eq cfg.vertices (inst1 := inferInstance) (inst2 := Classical.decRel _) G
    rw [heq] at h2
    exact ⟨h1, h2⟩

/-! ## Encoding -/

/-- Ck-free encoding -/
def ckFreeEncoding (cfg : TuranConfig) : CNF (PropVar cfg.vertices) :=
  Encode.encodeCkFree cfg.vertices cfg.cycleSize

/-- At-least-m-edges encoding using sequential counter -/
def atLeastMEncoding (cfg : TuranConfig) : CNF (PropVar cfg.vertices) :=
  (Encode.encodeAtLeastK cfg.vertices (allEdgeVars cfg.vertices) cfg.minEdges 0).1

/-- Combined encoding: Ck-free AND at-least-m-edges -/
def turanEncoding (cfg : TuranConfig) : CNF (PropVar cfg.vertices) :=
  ckFreeEncoding cfg ++ atLeastMEncoding cfg

/-! ## Encoding Specification -/

/-- The encoding specification for the Turán violation property -/
noncomputable def turanSpec (cfg : TuranConfig) : EncodingSpec cfg.vertices where
  property := turanViolationPropertyClassical cfg
  property_iso_invariant := by
    intro G H e
    unfold turanViolationPropertyClassical turanViolationProperty
    constructor
    · intro ⟨hfree, hedges⟩
      constructor
      · exact (Constraint.NoCycleOfLength_iso_invariant e cfg.cycleSize).mp hfree
      · rw [← edgeCountAssignment_iso_invariant cfg.vertices G H e]
        exact hedges
    · intro ⟨hfree, hedges⟩
      constructor
      · exact (Constraint.NoCycleOfLength_iso_invariant e cfg.cycleSize).mpr hfree
      · rw [← edgeCountAssignment_iso_invariant cfg.vertices H G e.symm]
        exact hedges
  encoding := turanEncoding cfg
  complete := by
    intro σ ⟨hfree, hedges⟩
    -- Use encodeCkFree_complete for the Ck-free part
    have hck_sat : CNF.eval σ (ckFreeEncoding cfg) = true :=
      Encode.encodeCkFree_complete σ hfree
    -- hedges: edge count of graph from σ >= minEdges
    -- The edge count of the round-trip equals the edge count of σ
    have hcount : ((allEdgeVars cfg.vertices).map σ).countP id >= cfg.minEdges := by
      unfold edgeCountAssignment at hedges
      have heq := fromSimpleGraph_eq cfg.vertices (inst1 := Classical.decRel _)
                    (inst2 := (PropGraph.fromAssignment σ).toSimpleGraph_decidableAdj)
                    (PropGraph.fromAssignment σ).toSimpleGraph
      simp only [heq] at hedges
      rw [← edgeCount_roundtrip_eq cfg.vertices σ]
      exact hedges
    obtain ⟨σ', hagree, hatleast_sat⟩ :=
      Encode.encodeAtLeastK_complete σ (allEdgeVars cfg.vertices) cfg.minEdges 0 hcount
        (allEdgeVars_are_edges cfg.vertices)
    use σ'
    constructor
    · intro i j h
      exact hagree (PropVar.edge i j h) (edge_mem_allEdgeVars cfg.vertices i j h)
    · show CNF.eval σ' (turanEncoding cfg) = true
      unfold turanEncoding ckFreeEncoding atLeastMEncoding
      rw [CNF.eval_append_iff]
      constructor
      · -- Ck-free part: σ' agrees with σ on edges, so same evaluation
        have hagree_edges : Assignment.agreeOnEdges σ' σ := fun i j h =>
          hagree (PropVar.edge i j h) (edge_mem_allEdgeVars cfg.vertices i j h)
        rw [encodeCkFree_eval_agreeOnEdges σ' σ hagree_edges]
        unfold ckFreeEncoding at hck_sat
        exact hck_sat
      · exact hatleast_sat

/-! ## Main Theorem -/

/-- Generalized Turán impossibility theorem.

    Given:
    - cfg: TuranConfig specifying n vertices, k-cycles to forbid, m minimum edges
    - symBreakCert: verified symmetry-breaking certificate
    - combinedCNF: the Nat-indexed CNF matching encoding + symbreak
    - lratProof: LRAT proof certifying UNSAT
    - hLRAT: proof that LRAT verification passes

    Proves: No graph G on n vertices satisfies both:
    1. G has no k-cycles (NoCycleOfLength G k)
    2. G has at least m edges -/
theorem turan_no_violation (cfg : TuranConfig)
    (symBreakCert : SymBreakCertificate cfg.vertices)
    (combinedCNF : CNF Nat)
    (hcombined : combinedCNF = propCNFToNatCNF cfg.vertices
      ((turanSpec cfg).encoding ++ symBreakCert.toPropCNF))
    (lratProof : Array Std.Tactic.BVDecide.LRAT.IntAction)
    (hLRAT : LRAT.checkProof lratProof combinedCNF = true) :
    ∀ G : SimpleGraph (Fin cfg.vertices), [DecidableRel G.Adj] →
      ¬turanViolationProperty cfg G := by
  intro G _ hprop
  have hclassical : turanViolationPropertyClassical cfg G :=
    (turanViolationProperty_iff cfg G).mpr hprop
  exact trustModel_impossibility cfg.vertices (turanSpec cfg) symBreakCert combinedCNF hcombined
    lratProof hLRAT G hclassical

/-- Alternative formulation: There does not exist a graph satisfying the violation property.

    This is logically equivalent to turan_no_violation but uses a negated existential
    quantifier which may be more readable: "There does not exist a Ck-free graph on
    n vertices with at least m edges." -/
theorem turan_no_exists (cfg : TuranConfig)
    (symBreakCert : SymBreakCertificate cfg.vertices)
    (combinedCNF : CNF Nat)
    (hcombined : combinedCNF = propCNFToNatCNF cfg.vertices
      ((turanSpec cfg).encoding ++ symBreakCert.toPropCNF))
    (lratProof : Array Std.Tactic.BVDecide.LRAT.IntAction)
    (hLRAT : LRAT.checkProof lratProof combinedCNF = true) :
    ¬∃ G : SimpleGraph (Fin cfg.vertices), turanViolationPropertyClassical cfg G := by
  intro ⟨G, hG⟩
  haveI : DecidableRel G.Adj := Classical.decRel _
  have hprop : turanViolationProperty cfg G := (turanViolationProperty_iff cfg G).mp hG
  exact turan_no_violation cfg symBreakCert combinedCNF hcombined lratProof hLRAT G hprop

/-- Corollary: Every Ck-free graph on n vertices has fewer than m edges.

    This follows directly from the main theorem: if G is Ck-free,
    it cannot have >= m edges, so it must have < m edges. -/
theorem turan_max_edges (cfg : TuranConfig)
    (symBreakCert : SymBreakCertificate cfg.vertices)
    (combinedCNF : CNF Nat)
    (hcombined : combinedCNF = propCNFToNatCNF cfg.vertices
      ((turanSpec cfg).encoding ++ symBreakCert.toPropCNF))
    (lratProof : Array Std.Tactic.BVDecide.LRAT.IntAction)
    (hLRAT : LRAT.checkProof lratProof combinedCNF = true) :
    ∀ G : SimpleGraph (Fin cfg.vertices), [DecidableRel G.Adj] →
      Constraint.NoCycleOfLength G cfg.cycleSize →
      edgeCountAssignment cfg.vertices (PropGraph.fromSimpleGraph G).toAssignment < cfg.minEdges := by
  intro G _ hfree
  by_contra h
  push_neg at h
  have hprop : turanViolationProperty cfg G := ⟨hfree, h⟩
  exact turan_no_violation cfg symBreakCert combinedCNF hcombined lratProof hLRAT G hprop

/-! ## Common Configurations -/

/-- Triangle-free configuration: no cycles of length 3 -/
def triangleFreeConfig (n m : Nat) : TuranConfig where
  vertices := n
  cycleSize := 3
  minEdges := m

/-- C4-free configuration: no cycles of length 4 -/
def c4FreeConfig (n m : Nat) : TuranConfig where
  vertices := n
  cycleSize := 4
  minEdges := m

/-- C5-free configuration: no cycles of length 5 -/
def c5FreeConfig (n m : Nat) : TuranConfig where
  vertices := n
  cycleSize := 5
  minEdges := m

/-- General Ck-free configuration -/
def ckFreeConfig (n k m : Nat) (hk : k >= 3 := by decide) : TuranConfig where
  vertices := n
  cycleSize := k
  minEdges := m
  hCycleSize := hk

/-- No-exists formulation with decidable adjacency (non-classical) -/
theorem turan_no_exists_decidable (cfg : TuranConfig)
    (symBreakCert : SymBreakCertificate cfg.vertices)
    (combinedCNF : CNF Nat)
    (hcombined : combinedCNF = propCNFToNatCNF cfg.vertices
      ((turanSpec cfg).encoding ++ symBreakCert.toPropCNF))
    (lratProof : Array Std.Tactic.BVDecide.LRAT.IntAction)
    (hLRAT : LRAT.checkProof lratProof combinedCNF = true) :
    ¬∃ (G : SimpleGraph (Fin cfg.vertices)) (_ : DecidableRel G.Adj),
      turanViolationProperty cfg G := by
  intro ⟨G, inst, hG⟩
  exact @turan_no_violation cfg symBreakCert combinedCNF hcombined lratProof hLRAT G inst hG

end TuranGeneral
