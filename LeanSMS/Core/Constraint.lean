/-
  LeanSMS - Constraint DSL
  Inductive constraint types with Mathlib-based semantics
-/

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Walk
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Coloring
import Mathlib.Data.List.Nodup
import LeanSMS.Core.CNF

namespace LeanSMS

/-- Inductive constraint DSL for graph properties -/
inductive Constraint (n : Nat) where
  | triangleFree : Constraint n
  | cliqueFree (k : Nat) : Constraint n
  | minDegree (d : Nat) : Constraint n
  | maxDegree (d : Nat) : Constraint n
  | ckFree (k : Nat) : Constraint n      -- Forbid k-cycles (Cₖ-free)
  | minGirth (g : Nat) : Constraint n    -- Girth at least g (no cycles < g)
  | minGirthCompact (g : Nat) : Constraint n  -- Same semantics, compact encoding
  | diameter2 : Constraint n             -- Diameter at most 2
  | diameter2Critical : Constraint n     -- Diameter-2-critical (D2C)
  | nonBipartite : Constraint n          -- Graph is not bipartite
  | minEdges (m : Nat) : Constraint n    -- At least m edges
  deriving Repr

/-- PropGraph: propositional representation of a graph -/
structure PropGraph (n : Nat) where
  edge : Fin n → Fin n → Bool
  symm : ∀ i j, edge i j = edge j i
  irrefl : ∀ i, edge i i = false

namespace PropGraph

/-- Create PropGraph from an assignment (edge variables only) -/
def fromAssignment (σ : Assignment n) : PropGraph n where
  edge i j :=
    if h : i < j then σ (.edge i j h)
    else if h' : j < i then σ (.edge j i h')
    else false
  symm := by
    intro i j
    by_cases h1 : i < j
    · simp only [dif_pos h1]
      have h2 : ¬ (j < i) := Nat.lt_asymm h1
      simp only [dif_neg h2]
    · simp only [dif_neg h1]
  irrefl := by
    intro i
    have h1 : ¬ (i < i) := Nat.lt_irrefl _
    simp only [dif_neg h1]

/-- Convert PropGraph to Mathlib SimpleGraph -/
def toSimpleGraph (pg : PropGraph n) : SimpleGraph (Fin n) where
  Adj i j := pg.edge i j = true
  symm := by
    intro i j h
    rw [pg.symm]
    exact h
  loopless := by
    intro i h
    rw [pg.irrefl] at h
    exact Bool.false_ne_true h

/-- The adjacency relation of PropGraph.toSimpleGraph is decidable -/
instance toSimpleGraph_decidableAdj (pg : PropGraph n) : DecidableRel pg.toSimpleGraph.Adj :=
  fun i j => decidable_of_iff (pg.edge i j = true) Iff.rfl

/-- Convert a SimpleGraph to PropGraph -/
def fromSimpleGraph (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : PropGraph n where
  edge i j := decide (G.Adj i j)
  symm := by intro i j; simp [G.adj_comm]
  irrefl := by intro i; simp

/-- Round-trip: fromSimpleGraph ∘ toSimpleGraph = id -/
theorem fromSimpleGraph_toSimpleGraph (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (fromSimpleGraph G).toSimpleGraph = G := by
  ext i j
  simp only [fromSimpleGraph, toSimpleGraph]
  constructor
  · intro h; exact of_decide_eq_true h
  · intro h; exact decide_eq_true h

/-- PropGraph extensionality: two PropGraphs are equal iff their edge functions agree -/
@[ext]
theorem ext {G H : PropGraph n} (h : ∀ i j, G.edge i j = H.edge i j) : G = H := by
  cases G
  cases H
  simp only [mk.injEq]
  funext i j
  exact h i j

/-- Convert a PropGraph to an assignment on PropVar.
    Edge variables get their value from the graph; aux variables default to false. -/
def toAssignment (G : PropGraph n) : Assignment n := fun v =>
  match v with
  | .edge i j _ => G.edge i j
  | .aux _ => false

/-- toAssignment and fromAssignment are inverse on edge variables -/
theorem toAssignment_fromAssignment_edge (σ : Assignment n) (i j : Fin n) (h : i < j) :
    (fromAssignment σ).toAssignment (.edge i j h) = σ (.edge i j h) := by
  simp only [toAssignment, fromAssignment, h, ↓reduceDIte]

/-- fromAssignment of toAssignment gives the same graph -/
theorem fromAssignment_toAssignment (G : PropGraph n) :
    fromAssignment G.toAssignment = G := by
  ext i j
  show (fromAssignment G.toAssignment).edge i j = G.edge i j
  simp only [fromAssignment, toAssignment]
  by_cases h : i < j
  · simp [h]
  · by_cases h' : j < i
    · simp [h, h', G.symm]
    · have heq : i = j := Fin.ext (Nat.le_antisymm (Nat.le_of_not_lt h') (Nat.le_of_not_lt h))
      simp [heq, G.irrefl]

end PropGraph

namespace Constraint

/-- A graph has no k-cycle if there is no cycle of length exactly k.
    A cycle of length k visits k distinct vertices and returns to the start. -/
def NoCycleOfLength (G : SimpleGraph (Fin n)) (k : Nat) : Prop :=
  ∀ (v : Fin n) (w : G.Walk v v), w.IsCycle → w.length ≠ k

/-- A graph has girth at least g if it has no cycles of length less than g.
    Equivalently, the shortest cycle (if any) has length ≥ g. -/
def GirthAtLeast (G : SimpleGraph (Fin n)) (g : Nat) : Prop :=
  ∀ (v : Fin n) (w : G.Walk v v), w.IsCycle → g ≤ w.length

/-- A graph has diameter at most 2: every pair of distinct vertices is either
    adjacent or shares a common neighbor. -/
def IsDiameter2 (G : SimpleGraph (Fin n)) : Prop :=
  ∀ i j : Fin n, i ≠ j → G.Adj i j ∨ ∃ k, G.Adj i k ∧ G.Adj k j

/-- An edge (i,j) is critical for diameter 2 if removing it increases the diameter.
    After removing edge (i,j), there exist vertices v1, v2 with distance > 2. -/
def IsCriticalEdge (G : SimpleGraph (Fin n)) (i j : Fin n) : Prop :=
  G.Adj i j →
    ∃ v1 v2 : Fin n, v1 ≠ v2 ∧
      ¬(G.deleteEdges {s(i,j)}).Adj v1 v2 ∧
      ¬∃ k, (G.deleteEdges {s(i,j)}).Adj v1 k ∧ (G.deleteEdges {s(i,j)}).Adj k v2

/-- A graph is diameter-2-critical (D2C): has diameter 2 and every edge is critical. -/
def IsDiameter2Critical (G : SimpleGraph (Fin n)) : Prop :=
  IsDiameter2 G ∧ ∀ i j, IsCriticalEdge G i j

/-- The second neighborhood of vertex v contains an edge (non-bipartite witness).
    There exist u, w such that u and w are both non-adjacent to v but adjacent to each other. -/
def HasNonBipartiteWitness (G : SimpleGraph (Fin n)) (v : Fin n) : Prop :=
  ∃ u w : Fin n, u ≠ w ∧ ¬G.Adj v u ∧ ¬G.Adj v w ∧ G.Adj u w

/-- Ordered version of HasNonBipartiteWitness used in encodings.
    Requires v.val < u.val < w.val for deterministic witness selection. -/
def HasNonBipartiteWitnessOrdered (G : SimpleGraph (Fin n)) (v : Fin n) : Prop :=
  ∃ u w : Fin n, v.val < u.val ∧ u < w ∧ ¬G.Adj v u ∧ ¬G.Adj v w ∧ G.Adj u w

/-- The ordered witness implies the general witness -/
lemma HasNonBipartiteWitnessOrdered_implies_HasNonBipartiteWitness
    (G : SimpleGraph (Fin n)) (v : Fin n) :
    HasNonBipartiteWitnessOrdered G v → HasNonBipartiteWitness G v := by
  intro ⟨u, w, _, huw, hvu, hvw, hadj⟩
  exact ⟨u, w, Fin.ne_of_lt huw, hvu, hvw, hadj⟩

/-- The first neighborhood of vertex v contains an edge (triangle witness).
    There exist x, y both adjacent to v and also adjacent to each other,
    forming a triangle with v. -/
def HasFirstNeighborhoodWitness (G : SimpleGraph (Fin n)) (v : Fin n) : Prop :=
  ∃ x y : Fin n, x ≠ y ∧ G.Adj v x ∧ G.Adj v y ∧ G.Adj x y

/-- Ordered version of HasFirstNeighborhoodWitness used in encodings.
    Requires v.val < x.val < y.val for deterministic witness selection. -/
def HasFirstNeighborhoodWitnessOrdered (G : SimpleGraph (Fin n)) (v : Fin n) : Prop :=
  ∃ x y : Fin n, v.val < x.val ∧ x < y ∧ G.Adj v x ∧ G.Adj v y ∧ G.Adj x y

/-- The ordered first neighborhood witness implies the general witness -/
lemma HasFirstNeighborhoodWitnessOrdered_implies_HasFirstNeighborhoodWitness
    (G : SimpleGraph (Fin n)) (v : Fin n) :
    HasFirstNeighborhoodWitnessOrdered G v → HasFirstNeighborhoodWitness G v := by
  intro ⟨x, y, _, hxy, hvx, hvy, hadj⟩
  exact ⟨x, y, Fin.ne_of_lt hxy, hvx, hvy, hadj⟩

/-! ## Proper Bipartiteness Definitions

These definitions use the standard mathematical definition of bipartiteness
(2-colorability) from Mathlib, rather than witness-based characterizations. -/

/-- A graph is bipartite iff it is 2-colorable.
    This is the standard mathematical definition. -/
def IsBipartite (G : SimpleGraph (Fin n)) : Prop := G.Colorable 2

/-- A graph is non-bipartite iff it is not 2-colorable.
    Equivalently, it contains an odd cycle. -/
def IsNonBipartite (G : SimpleGraph (Fin n)) : Prop := ¬IsBipartite G

/-- There exists a vertex whose second neighborhood contains an edge.
    NOTE: This is NOT the definition of non-bipartiteness, but a consequence
    for diameter-2 graphs. See `nonBipartite_diameter2_witness_exists`. -/
def HasSecondNeighborhoodEdge (G : SimpleGraph (Fin n)) : Prop :=
  ∃ v : Fin n, HasNonBipartiteWitness G v

open Classical in
/-- Coloring function for the contraposition proof of nonBipartite_diameter2_witness_exists.
    Colors neighbors of v with 1, everything else (v and non-neighbors) with 0. -/
private noncomputable def bipartiteColoring (G : SimpleGraph (Fin n)) (v : Fin n) : Fin n → Fin 2 :=
  fun u => if G.Adj v u then 1 else 0

/-- The bipartite coloring is valid when neither witness type exists. -/
private lemma bipartiteColoring_valid (G : SimpleGraph (Fin n)) (v : Fin n)
    (hNoFirst : ¬HasFirstNeighborhoodWitness G v)
    (hNoSecond : ¬HasNonBipartiteWitness G v)
    {u w : Fin n} (hadj : G.Adj u w) :
    bipartiteColoring G v u ≠ bipartiteColoring G v w := by
  unfold bipartiteColoring
  by_cases hu : G.Adj v u <;> by_cases hw : G.Adj v w <;> simp only [hu, hw, ↓reduceIte]
  · -- Both in N₁: edge contradicts hNoFirst
    have hne : u ≠ w := G.ne_of_adj hadj
    exact absurd ⟨u, w, hne, hu, hw, hadj⟩ hNoFirst
  · exact (by decide : (1 : Fin 2) ≠ 0)
  · exact (by decide : (0 : Fin 2) ≠ 1)
  · -- Both in {v} ∪ N₂
    have hne : u ≠ w := G.ne_of_adj hadj
    by_cases huv : u = v
    · exact absurd (huv ▸ hadj) hw  -- v adj to w contradicts hw
    · by_cases hwv : w = v
      · exact absurd (hwv ▸ G.symm hadj) hu  -- w adj to u contradicts hu
      · -- Both in N₂: edge contradicts hNoSecond
        exact absurd ⟨u, w, hne, hu, hw, hadj⟩ hNoSecond

/-- Construct a Coloring object from the bipartite coloring function. -/
private noncomputable def mkBipartiteColoring (G : SimpleGraph (Fin n)) (v : Fin n)
    (hNoFirst : ¬HasFirstNeighborhoodWitness G v)
    (hNoSecond : ¬HasNonBipartiteWitness G v) : G.Coloring (Fin 2) :=
  SimpleGraph.Coloring.mk (bipartiteColoring G v)
    (bipartiteColoring_valid G v hNoFirst hNoSecond)

/-- Key theorem: In a diameter-2 non-bipartite graph, for any vertex v,
    either v's first neighborhood contains an edge (triangle),
    or v's second neighborhood contains an edge.

    This connects the proper definition of non-bipartiteness to the
    witness-based characterization used in the Murty-Simon encoding. -/
theorem nonBipartite_diameter2_witness_exists (G : SimpleGraph (Fin n))
    (_hD2 : IsDiameter2 G) (hNonBip : IsNonBipartite G) (v : Fin n) :
    HasFirstNeighborhoodWitness G v ∨ HasNonBipartiteWitness G v := by
  by_contra h
  push_neg at h
  obtain ⟨hNoFirst, hNoSecond⟩ := h
  have hColorable : G.Colorable 2 := ⟨mkBipartiteColoring G v hNoFirst hNoSecond⟩
  exact hNonBip hColorable

/-- Edge count of a finite graph (number of edges).
    Uses list-based computation matching the encoding proofs. -/
def EdgeCount (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Nat :=
  ((List.finRange n).flatMap fun i =>
    ((List.finRange n).filter (i < ·)).filter fun j => G.Adj i j).length

/-! ## Edge Variable Infrastructure

These definitions support counting edges via propositional assignments,
which is needed for the encoding completeness proofs. -/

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

/-- Edge count via assignment is preserved under graph isomorphism -/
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

/-- Semantic interpretation of constraints using Mathlib.
    For degree constraints, we require decidable adjacency to compute degree. -/
def sem (c : Constraint n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  match c with
  | .triangleFree => G.CliqueFree 3
  | .cliqueFree k => G.CliqueFree k
  | .minDegree d => ∀ v, d ≤ G.degree v
  | .maxDegree d => ∀ v, G.degree v ≤ d
  | .ckFree k => NoCycleOfLength G k
  | .minGirth g => GirthAtLeast G g
  | .minGirthCompact g => GirthAtLeast G g  -- Same semantics, different encoding
  | .diameter2 => IsDiameter2 G
  | .diameter2Critical => IsDiameter2Critical G
  | .nonBipartite => IsNonBipartite G
  | .minEdges m => m ≤ EdgeCount G

/-! ## Isomorphism Invariance Helper Lemmas -/

/-- NoCycleOfLength is isomorphism-invariant.
    Key insight: Walk.map preserves cycles (under injective maps) and length. -/
theorem NoCycleOfLength_iso_invariant {G H : SimpleGraph (Fin n)} (e : G ≃g H) (k : Nat) :
    NoCycleOfLength G k ↔ NoCycleOfLength H k := by
  constructor
  · -- Forward: G has no k-cycle → H has no k-cycle
    intro hG v w hw_cycle hw_len
    -- Map the cycle back to G using e.symm
    let f := e.symm.toHom
    let w' := w.map f
    -- e.symm is injective (isomorphisms are bijective)
    have hinj : Function.Injective f := e.symm.injective
    -- w' is a cycle in G (cycles preserved under injective maps)
    have hw'_cycle : w'.IsCycle :=
      (SimpleGraph.Walk.map_isCycle_iff_of_injective hinj).mpr hw_cycle
    -- w' has the same length as w
    have hw'_len : w'.length = k := by
      rw [SimpleGraph.Walk.length_map]
      exact hw_len
    -- But hG says no cycle in G has length k
    exact hG (e.symm v) w' hw'_cycle hw'_len
  · -- Backward: H has no k-cycle → G has no k-cycle (symmetric)
    intro hH v w hw_cycle hw_len
    let f := e.toHom
    let w' := w.map f
    have hinj : Function.Injective f := e.injective
    have hw'_cycle : w'.IsCycle :=
      (SimpleGraph.Walk.map_isCycle_iff_of_injective hinj).mpr hw_cycle
    have hw'_len : w'.length = k := by
      rw [SimpleGraph.Walk.length_map]
      exact hw_len
    exact hH (e v) w' hw'_cycle hw'_len

/-- GirthAtLeast is isomorphism-invariant.
    If all cycles in G have length ≥ g, so do all cycles in H (and vice versa). -/
theorem GirthAtLeast_iso_invariant {G H : SimpleGraph (Fin n)} (e : G ≃g H) (g : Nat) :
    GirthAtLeast G g ↔ GirthAtLeast H g := by
  constructor
  · -- Forward: girth(G) ≥ g → girth(H) ≥ g
    intro hG v w hw_cycle
    let f := e.symm.toHom
    let w' := w.map f
    have hinj : Function.Injective f := e.symm.injective
    have hw'_cycle := (SimpleGraph.Walk.map_isCycle_iff_of_injective hinj).mpr hw_cycle
    have := hG (e.symm v) w' hw'_cycle
    rw [SimpleGraph.Walk.length_map] at this
    exact this
  · -- Backward: girth(H) ≥ g → girth(G) ≥ g
    intro hH v w hw_cycle
    let f := e.toHom
    let w' := w.map f
    have hinj : Function.Injective f := e.injective
    have hw'_cycle := (SimpleGraph.Walk.map_isCycle_iff_of_injective hinj).mpr hw_cycle
    have := hH (e v) w' hw'_cycle
    rw [SimpleGraph.Walk.length_map] at this
    exact this

/-- IsDiameter2 is isomorphism-invariant.
    Adjacency and common neighbors are preserved by isomorphism. -/
theorem IsDiameter2_iso_invariant {G H : SimpleGraph (Fin n)} (e : G ≃g H) :
    IsDiameter2 G ↔ IsDiameter2 H := by
  constructor
  · intro hG i j hij
    have hG' := hG (e.symm i) (e.symm j) (e.symm.injective.ne hij)
    rcases hG' with hadj | ⟨k, hik, hkj⟩
    · left
      convert e.map_adj_iff.mpr hadj using 1; all_goals simp
    · right
      use e k
      constructor
      · convert e.map_adj_iff.mpr hik using 1; all_goals simp
      · convert e.map_adj_iff.mpr hkj using 1; all_goals simp
  · intro hH i j hij
    have hH' := hH (e i) (e j) (e.injective.ne hij)
    rcases hH' with hadj | ⟨k, hik, hkj⟩
    · left
      exact e.map_adj_iff.mp hadj
    · right
      use e.symm k
      constructor
      · convert e.symm.map_adj_iff.mpr hik using 1; all_goals simp
      · convert e.symm.map_adj_iff.mpr hkj using 1; all_goals simp

/-- IsDiameter2Critical is isomorphism-invariant.
    This follows from IsDiameter2 invariance and the fact that edge criticality
    is preserved under isomorphism. -/
theorem IsDiameter2Critical_iso_invariant {G H : SimpleGraph (Fin n)} (e : G ≃g H) :
    IsDiameter2Critical G ↔ IsDiameter2Critical H := by
  unfold IsDiameter2Critical
  constructor
  · intro ⟨hd2, hcrit⟩
    constructor
    · exact IsDiameter2_iso_invariant e |>.mp hd2
    · intro i j hadj
      -- Map back to G and use criticality there
      have hadj' : G.Adj (e.symm i) (e.symm j) := by
        have h := e.symm.map_adj_iff.mpr hadj
        simp at h
        exact h
      obtain ⟨v1, v2, hne, hnadj, hnocn⟩ := hcrit (e.symm i) (e.symm j) hadj'
      use e v1, e v2
      refine ⟨e.injective.ne hne, ?_, ?_⟩
      · -- Show non-adjacency in H.deleteEdges
        intro hadj_del
        apply hnadj
        simp only [SimpleGraph.deleteEdges_adj] at hadj_del ⊢
        constructor
        · convert e.symm.map_adj_iff.mpr hadj_del.1 using 1; all_goals simp
        · intro hmem
          apply hadj_del.2
          simp only [Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hmem ⊢
          rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · -- Show no common neighbor in H.deleteEdges
        intro ⟨k, hv1k, hkv2⟩
        apply hnocn
        use e.symm k
        simp only [SimpleGraph.deleteEdges_adj] at hv1k hkv2 ⊢
        constructor
        · constructor
          · convert e.symm.map_adj_iff.mpr hv1k.1 using 1; all_goals simp
          · intro hmem
            apply hv1k.2
            simp only [Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hmem ⊢
            rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left; exact And.intro (by rw [h1]; simp) (e.symm.injective h2)
            · right; exact And.intro (by rw [h1]; simp) (e.symm.injective h2)
        · constructor
          · convert e.symm.map_adj_iff.mpr hkv2.1 using 1; all_goals simp
          · intro hmem
            apply hkv2.2
            simp only [Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hmem ⊢
            rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left; exact And.intro (e.symm.injective h1) (by rw [h2]; simp)
            · right; exact And.intro (e.symm.injective h1) (by rw [h2]; simp)
  · intro ⟨hd2, hcrit⟩
    constructor
    · exact IsDiameter2_iso_invariant e |>.mpr hd2
    · intro i j hadj
      have hadj' : H.Adj (e i) (e j) := e.map_adj_iff.mpr hadj
      obtain ⟨v1, v2, hne, hnadj, hnocn⟩ := hcrit (e i) (e j) hadj'
      use e.symm v1, e.symm v2
      refine ⟨e.symm.injective.ne hne, ?_, ?_⟩
      · intro hadj_del
        apply hnadj
        simp only [SimpleGraph.deleteEdges_adj] at hadj_del ⊢
        constructor
        · convert e.map_adj_iff.mpr hadj_del.1 using 1; all_goals simp
        · intro hmem
          apply hadj_del.2
          simp only [Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hmem ⊢
          rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · intro ⟨k, hv1k, hkv2⟩
        apply hnocn
        use e k
        simp only [SimpleGraph.deleteEdges_adj] at hv1k hkv2 ⊢
        constructor
        · constructor
          · convert e.map_adj_iff.mpr hv1k.1 using 1; all_goals simp
          · intro hmem
            apply hv1k.2
            simp only [Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hmem ⊢
            rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left; exact And.intro (by rw [h1]; simp) (e.injective h2)
            · right; exact And.intro (by rw [h1]; simp) (e.injective h2)
        · constructor
          · convert e.map_adj_iff.mpr hkv2.1 using 1; all_goals simp
          · intro hmem
            apply hkv2.2
            simp only [Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hmem ⊢
            rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left; exact And.intro (e.injective h1) (by rw [h2]; simp)
            · right; exact And.intro (e.injective h1) (by rw [h2]; simp)

/-- HasNonBipartiteWitness is isomorphism-invariant for any witness vertex.
    The witness vertex v maps to e(v), and the witnessing edge maps accordingly. -/
theorem HasNonBipartiteWitness_iso_invariant {G H : SimpleGraph (Fin n)} (e : G ≃g H) (v : Fin n) :
    HasNonBipartiteWitness G v ↔ HasNonBipartiteWitness H (e v) := by
  constructor
  · intro ⟨u, w, hne, hvu, hvw, huw⟩
    use e u, e w
    refine ⟨e.injective.ne hne, ?_, ?_, ?_⟩
    · intro hadj
      apply hvu
      exact e.map_adj_iff.mp hadj
    · intro hadj
      apply hvw
      exact e.map_adj_iff.mp hadj
    · exact e.map_adj_iff.mpr huw
  · intro ⟨u, w, hne, hvu, hvw, huw⟩
    use e.symm u, e.symm w
    refine ⟨e.symm.injective.ne hne, ?_, ?_, ?_⟩
    · intro hadj
      apply hvu
      have h := e.map_adj_iff.mpr hadj
      rw [e.apply_symm_apply] at h
      exact h
    · intro hadj
      apply hvw
      have h := e.map_adj_iff.mpr hadj
      rw [e.apply_symm_apply] at h
      exact h
    · exact e.symm.map_adj_iff.mpr huw

/-- IsNonBipartite is isomorphism-invariant: non-bipartiteness is a graph property.
    This follows from the fact that colorability is preserved under isomorphism. -/
theorem IsNonBipartite_iso_invariant {G H : SimpleGraph (Fin n)} (e : G ≃g H) :
    IsNonBipartite G ↔ IsNonBipartite H := by
  unfold IsNonBipartite IsBipartite
  constructor
  · intro hG hH
    apply hG
    obtain ⟨c⟩ := hH
    exact ⟨SimpleGraph.Coloring.mk (c ∘ e) (fun hvw => c.valid (e.map_adj_iff.mpr hvw))⟩
  · intro hH hG
    apply hH
    obtain ⟨c⟩ := hG
    exact ⟨SimpleGraph.Coloring.mk (c ∘ e.symm) (fun hvw => c.valid (e.symm.map_adj_iff.mpr hvw))⟩

/-- The list-based EdgeCount equals edgeFinset.card -/
lemma EdgeCount_eq_edgeFinset_card {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] :
    EdgeCount G = G.edgeFinset.card := by
  unfold EdgeCount
  -- Convert length of flatMap to sum of lengths
  rw [List.length_flatMap]
  -- The inner filter (i < ·) ∘ filter (G.Adj i ·) equals filter (i < · ∧ G.Adj i ·)
  have heq : ∀ i : Fin n,
      (((List.finRange n).filter (i < ·)).filter fun j => G.Adj i j).length =
      ((List.finRange n).filter (fun j => i < j ∧ G.Adj i j)).length := by
    intro i
    congr 1
    rw [List.filter_filter]
    apply List.filter_congr
    intro j _
    rw [Bool.decide_and, Bool.and_comm]
  -- Rewrite the map using heq
  have hmap : (List.finRange n).map (fun i =>
      (((List.finRange n).filter (i < ·)).filter fun j => G.Adj i j).length) =
      (List.finRange n).map (fun i =>
      ((List.finRange n).filter (fun j => i < j ∧ G.Adj i j)).length) := by
    apply List.map_congr_left
    intro i _
    exact heq i
  rw [hmap]
  -- Now use sum_inner_eq_card and orderedEdgePairs_card_eq_edgeFinset_card
  rw [sum_inner_eq_card n G, orderedEdgePairs_card_eq_edgeFinset_card n G]

/-- EdgeCount is isomorphism-invariant: isomorphic graphs have the same number of edges. -/
theorem EdgeCount_iso_invariant {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : EdgeCount G = EdgeCount H := by
  rw [EdgeCount_eq_edgeFinset_card, EdgeCount_eq_edgeFinset_card]
  exact e.card_edgeFinset_eq

/-- All constraints are isomorphism-invariant.
    This is crucial for SMS compatibility: SMS only outputs lex-minimal graphs,
    but since our properties are isomorphism-invariant, if any graph in an
    isomorphism class satisfies the constraints, so does the lex-minimal one. -/
theorem sem_iso_invariant (c : Constraint n) {G H : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    c.sem G ↔ c.sem H := by
  match c with
  | .triangleFree =>
    exact ⟨SimpleGraph.CliqueFree.comap e.symm.toEmbedding,
           SimpleGraph.CliqueFree.comap e.toEmbedding⟩
  | .cliqueFree k =>
    exact ⟨SimpleGraph.CliqueFree.comap e.symm.toEmbedding,
           SimpleGraph.CliqueFree.comap e.toEmbedding⟩
  | .minDegree d =>
    -- Degree is preserved by isomorphism: G.degree v = H.degree (e v)
    have degree_eq : ∀ v, G.degree v = H.degree (e v) := fun v => by
      rw [← G.card_neighborSet_eq_degree, ← H.card_neighborSet_eq_degree]
      exact Fintype.card_congr (e.mapNeighborSet v)
    constructor
    · intro hG v
      have h1 := hG (e.symm v)
      rw [degree_eq] at h1
      rw [e.apply_symm_apply] at h1
      exact h1
    · intro hH v
      rw [degree_eq v]
      exact hH (e v)
  | .maxDegree d =>
    -- Degree is preserved by isomorphism: G.degree v = H.degree (e v)
    have degree_eq : ∀ v, G.degree v = H.degree (e v) := fun v => by
      rw [← G.card_neighborSet_eq_degree, ← H.card_neighborSet_eq_degree]
      exact Fintype.card_congr (e.mapNeighborSet v)
    constructor
    · intro hG v
      have h1 := hG (e.symm v)
      rw [degree_eq] at h1
      rw [e.apply_symm_apply] at h1
      exact h1
    · intro hH v
      rw [degree_eq v]
      exact hH (e v)
  | .ckFree k =>
    -- Cycles are preserved by isomorphism: walks map to walks of same length
    exact NoCycleOfLength_iso_invariant e k
  | .minGirth g =>
    -- Girth is preserved by isomorphism: cycle lengths are invariant
    exact GirthAtLeast_iso_invariant e g
  | .minGirthCompact g =>
    -- Same semantics as minGirth
    exact GirthAtLeast_iso_invariant e g
  | .diameter2 =>
    -- Diameter is preserved by isomorphism
    exact IsDiameter2_iso_invariant e
  | .diameter2Critical =>
    -- D2C property is preserved by isomorphism
    exact IsDiameter2Critical_iso_invariant e
  | .nonBipartite =>
    -- Non-bipartite is a graph property, preserved by isomorphism
    exact IsNonBipartite_iso_invariant e
  | .minEdges m =>
    -- Edge count is preserved by isomorphism
    simp only [sem]
    rw [EdgeCount_iso_invariant e]

end Constraint

/-- A graph specification is a list of constraints -/
structure GraphSpec (n : Nat) where
  constraints : List (Constraint n)
  deriving Repr

namespace GraphSpec

/-- Semantic interpretation: all constraints must hold -/
def sem (spec : GraphSpec n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  ∀ c ∈ spec.constraints, c.sem G

/-- Create spec with single constraint -/
def single (c : Constraint n) : GraphSpec n := ⟨[c]⟩

/-- Combine two specs -/
def combine (s1 s2 : GraphSpec n) : GraphSpec n :=
  ⟨s1.constraints ++ s2.constraints⟩

instance : Append (GraphSpec n) := ⟨combine⟩

/-- Specifications are isomorphism-invariant (follows from constraint invariance) -/
theorem sem_iso_invariant (spec : GraphSpec n) {G H : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    spec.sem G ↔ spec.sem H :=
  forall_congr' fun c => forall_congr' fun _ => Constraint.sem_iso_invariant c e

end GraphSpec

end LeanSMS
