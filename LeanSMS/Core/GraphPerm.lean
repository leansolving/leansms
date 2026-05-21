/-
  LeanSMS - Graph Permutations
  Applying permutations to graphs with correct direction (using π.symm)
-/

import LeanSMS.Core.Constraint

namespace LeanSMS

namespace PropGraph

/-! ## Graph Permutation -/

/-- Apply permutation to graph: (π G).edge(i,j) = G.edge(π⁻¹(i), π⁻¹(j))

    This is the standard convention: vertex i in π(G) corresponds to vertex π⁻¹(i) in G.
    Equivalently, vertex v in G becomes vertex π(v) in π(G). -/
def permute (G : PropGraph n) (π : Equiv.Perm (Fin n)) : PropGraph n where
  edge i j := G.edge (π.symm i) (π.symm j)
  symm := by intro i j; simp [G.symm]
  irrefl := by intro i; simp [G.irrefl]

/-! ## Basic permutation properties -/

/-- Permuting by identity gives the same graph -/
theorem permute_refl (G : PropGraph n) : G.permute (Equiv.refl _) = G := by
  ext i j
  simp [permute]

/-- Permuting twice composes -/
theorem permute_trans (G : PropGraph n) (π₁ π₂ : Equiv.Perm (Fin n)) :
    (G.permute π₁).permute π₂ = G.permute (π₂ * π₁) := by
  ext i j
  rfl

/-- Edge lookup in permuted graph -/
theorem permute_edge (G : PropGraph n) (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    (G.permute π).edge i j = G.edge (π.symm i) (π.symm j) := rfl

/-- Alternative form: if we know the preimages -/
theorem edge_permute_of (G : PropGraph n) (π : Equiv.Perm (Fin n)) (i j u v : Fin n)
    (hu : π.symm i = u) (hv : π.symm j = v) :
    (G.permute π).edge i j = G.edge u v := by
  simp [permute, hu, hv]

/-! ## Self-mapped edge lemma (critical for symmetry breaking verification) -/

/-- An edge (i, j) is self-mapped by π if {π⁻¹(i), π⁻¹(j)} = {i, j} as unordered pairs -/
def isSelfMappedEdge (π : Equiv.Perm (Fin n)) (i j : Fin n) : Bool :=
  let ui := π.symm i
  let uj := π.symm j
  (ui == i && uj == j) || (ui == j && uj == i)

/-- For self-mapped edges, permutation preserves edge value -/
theorem permute_edge_of_self_mapped (G : PropGraph n) (π : Equiv.Perm (Fin n))
    (i j : Fin n) (h : isSelfMappedEdge π i j = true) :
    (G.permute π).edge i j = G.edge i j := by
  unfold isSelfMappedEdge at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  cases h with
  | inl h =>
    simp [permute, h.1, h.2]
  | inr h =>
    simp [permute, h.1, h.2, G.symm]

end PropGraph

/-! ## Verification tests -/

-- Test swap permutation on n=4
private def swap01 : Equiv.Perm (Fin 4) := Equiv.swap 0 1

-- Helper lemma for irreflexivity proofs
private theorem irrefl_helper (i : Fin n) (a b : Nat) (hab : a ≠ b) :
    ((i.val == a && i.val == b) || (i.val == b && i.val == a)) = false := by
  have h1 : (i.val == a && i.val == b) = false := by
    cases h : (i.val == a) <;> simp
    · simp only [beq_iff_eq] at h; simp_all
  have h2 : (i.val == b && i.val == a) = false := by
    cases h : (i.val == b) <;> simp
    · simp only [beq_iff_eq] at h; simp_all
  simp [h1, h2]

-- Create test graph: only edge (0,1) present
private def testGraph1 : PropGraph 4 where
  edge i j := i.val == 0 && j.val == 1 || i.val == 1 && j.val == 0
  symm := by intro i j; simp only [Bool.or_comm, Bool.and_comm]
  irrefl := fun i => irrefl_helper i 0 1 (by decide)

-- After swapping 0↔1: edge (0,1) should still be present (it's self-mapped)
#guard (testGraph1.permute swap01).edge 0 1 == testGraph1.edge 0 1

-- Create test graph: edge (0,2) present
private def testGraph2 : PropGraph 4 where
  edge i j := i.val == 0 && j.val == 2 || i.val == 2 && j.val == 0
  symm := by intro i j; simp only [Bool.or_comm, Bool.and_comm]
  irrefl := fun i => irrefl_helper i 0 2 (by decide)

end LeanSMS
