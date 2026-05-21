/-
  LeanSMS - Propositional Variables
  Edge variable numbering following SMS convention
-/

namespace LeanSMS

/-- Propositional variable: either an edge variable or an auxiliary variable -/
inductive PropVar (n : Nat) where
  | edge (i j : Fin n) (h : i < j) : PropVar n
  | aux (idx : Nat) : PropVar n
  deriving Repr

namespace PropVar

/-- SMS edge variable numbering: row-wise upper triangle (0-indexed internally)
    n=4: e_{0,1}→0, e_{0,2}→1, e_{0,3}→2, e_{1,2}→3, e_{1,3}→4, e_{2,3}→5
    Note: DIMACS files use 1-indexed (add 1 at output boundary) -/
def edgeVarIndex (n : Nat) (i j : Fin n) (_h : i < j) : Nat :=
  i.val * (2 * n - i.val - 1) / 2 + (j.val - i.val - 1)

/-- Number of edge variables for n vertices -/
def edgeVarCount (n : Nat) : Nat := n * (n - 1) / 2

/-- Convert PropVar to internal variable number (0-indexed).
    Edge vars: 0..(edgeVarCount n - 1)
    Aux vars: auxOffset + idx (default auxOffset = edgeVarCount n) -/
def toNat (v : PropVar n) (auxOffset : Nat := edgeVarCount n) : Nat :=
  match v with
  | .edge i j h => edgeVarIndex n i j h
  | .aux idx => auxOffset + idx

/-- Alias for backward compatibility -/
abbrev toDIMACS (n : Nat) (v : PropVar n) (auxOffset : Nat := edgeVarCount n) : Nat :=
  v.toNat auxOffset

/-- Verification tests for edge numbering (n=4, 0-indexed) -/
def testEdgeNumbering4 : Bool :=
  edgeVarIndex 4 ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) == 0 &&
  edgeVarIndex 4 ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) == 1 &&
  edgeVarIndex 4 ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide) == 2 &&
  edgeVarIndex 4 ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) == 3 &&
  edgeVarIndex 4 ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide) == 4 &&
  edgeVarIndex 4 ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) == 5

#guard testEdgeNumbering4

/-- Verification tests for edge numbering (n=5, 0-indexed) -/
def testEdgeNumbering5 : Bool :=
  edgeVarIndex 5 ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) == 0 &&
  edgeVarIndex 5 ⟨0, by decide⟩ ⟨4, by decide⟩ (by decide) == 3 &&
  edgeVarIndex 5 ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) == 4 &&
  edgeVarIndex 5 ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide) == 9

#guard testEdgeNumbering5

end PropVar

end LeanSMS
