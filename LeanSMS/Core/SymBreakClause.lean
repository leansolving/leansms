/-
  LeanSMS - Symmetry-Breaking Clauses
  Data structures for SMS symmetry-breaking clauses with verification
-/

import LeanSMS.Core.LexOrder
import LeanSMS.Core.GraphPerm
import LeanSMS.Core.CNF
import LeanSMS.Core.PropVar

namespace LeanSMS

/-! ## Signed Edge Literal -/

/-- An edge literal with polarity: true = present, false = absent -/
structure SignedEdge (n : Nat) where
  u : Fin n
  v : Fin n
  h : u < v
  polarity : Bool
  deriving Repr

namespace SignedEdge

/-- True if the graph's edge matches the expected polarity -/
def eval (se : SignedEdge n) (G : PropGraph n) : Bool :=
  G.edge se.u se.v == se.polarity

/-- Smart constructor with auto-proofs -/
def mk' (u v : Nat) (polarity : Bool) (_hn : n > 0 := by decide)
    (hu : u < n := by decide) (hv : v < n := by decide)
    (huv : u < v := by decide) : SignedEdge n :=
  ⟨⟨u, hu⟩, ⟨v, hv⟩, huv, polarity⟩

instance : DecidableEq (SignedEdge n) := fun a b =>
  if h : a.u = b.u ∧ a.v = b.v ∧ a.polarity = b.polarity then
    isTrue (by cases a; cases b; simp_all)
  else
    isFalse (by intro heq; cases heq; simp_all)

end SignedEdge

/-! ## Symmetry-Breaking Clause -/

/-- A symmetry-breaking clause: a disjunction of signed edge literals with a witness permutation -/
structure SymBreakClause (n : Nat) where
  literals : List (SignedEdge n)
  permutation : Equiv.Perm (Fin n)

namespace SymBreakClause

structure WellFormed (c : SymBreakClause n) : Prop where
  nonempty : c.literals ≠ []

/-- Disjunction: true if any literal is satisfied -/
def eval (c : SymBreakClause n) (G : PropGraph n) : Bool :=
  c.literals.any (fun se => se.eval G)

def allFalse (c : SymBreakClause n) (G : PropGraph n) : Prop :=
  ∀ se ∈ c.literals, se.eval G = false

theorem allFalse_iff_eval_false (c : SymBreakClause n) (G : PropGraph n) :
    c.allFalse G ↔ c.eval G = false := by
  unfold allFalse eval
  induction c.literals with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.any_cons, List.mem_cons, forall_eq_or_imp, Bool.or_eq_false_iff]
    constructor
    · intro ⟨h1, h2⟩
      exact ⟨h1, ih.mp h2⟩
    · intro ⟨h1, h2⟩
      exact ⟨h1, ih.mpr h2⟩

/-! ## ValidForPerm -/

/-- Clause validity: all literals false implies G.permute(π⁻¹) <_lex G.
    This formalizes what SMS's mincheck guarantees. -/
structure ValidForPerm (c : SymBreakClause n) : Prop where
  wf : c.WellFormed
  domination_when_falsified : ∀ G : PropGraph n,
    c.allFalse G → (G.permute c.permutation.symm).lexLt G

/-! ## Conversion to CNF -/

/-- Convert to a CNF clause over Nat-indexed edge variables -/
def toClause (c : SymBreakClause n) : Clause Nat :=
  c.literals.map fun se =>
    let varNum := PropVar.toNat (PropVar.edge se.u se.v se.h)
    if se.polarity then
      Literal.pos varNum
    else
      Literal.neg varNum

def toCNF (clauses : List (SymBreakClause n)) : CNF Nat :=
  clauses.map toClause

end SymBreakClause

/-! ## Partial Graph -/

/-- Graph with some edges decided and others unknown -/
structure PartialGraph (n : Nat) where
  edge : Fin n → Fin n → Option Bool

namespace PartialGraph

def empty (n : Nat) : PartialGraph n where
  edge i j := if i = j then some false else none

def permute (P : PartialGraph n) (π : Equiv.Perm (Fin n)) : PartialGraph n where
  edge i j := P.edge (π.symm i) (π.symm j)

/-- P extends to G if they agree on all defined edges -/
def extendsTo (P : PartialGraph n) (G : PropGraph n) : Prop :=
  ∀ i j, match P.edge i j with
    | some b => G.edge i j = b
    | none => True

end PartialGraph

namespace SymBreakClause

/-- Build partial graph from falsified literals (edge value = !polarity) -/
def toPartialWhenFalse (c : SymBreakClause n) : PartialGraph n where
  edge i j :=
    let (lo, hi) := if i.val < j.val then (i, j) else (j, i)
    if i = j then some false
    else match c.literals.find? (fun se => se.u == lo ∧ se.v == hi) with
      | some se => some (!se.polarity)
      | none => none

/-- Find first edge where P is true and Q is false (indicator position) -/
def firstDefinedDiff (P Q : PartialGraph n) : Option (Fin n × Fin n) :=
  (allEdgesLex n).find? fun (i, j) =>
    match P.edge i j, Q.edge i j with
    | some true, some false => true
    | _, _ => false

/-- Check that all edges before bound are domination-safe for all completions -/
def verifyPrefix (π : Equiv.Perm (Fin n)) (P πP : PartialGraph n)
    (bound : Fin n × Fin n) : Bool :=
  ((allEdgesLex n).takeWhile (· != bound)).all fun (i, j) =>
    match P.edge i j, πP.edge i j with
    | none, none => PropGraph.isSelfMappedEdge π i j
    | some true, _ => true
    | _, some false => true
    | _, _ => false

/-- Main SBC verification function:
    Verify that falsifying all literals implies π⁻¹(G) <_lex G for all G -/
def verifyDominationFull (c : SymBreakClause n) : Bool :=
  if c.literals.isEmpty then false
  else
    let P := c.toPartialWhenFalse
    let π := c.permutation
    let πP := P.permute π.symm
    match firstDefinedDiff P πP with
    | none => false
    | some (i, j) =>
      verifyPrefix π P πP (i, j) &&
      P.edge i j == some true && πP.edge i j == some false

end SymBreakClause

/-! ## Verification tests -/

private def clauseIdentity : SymBreakClause 3 := {
  literals := [SignedEdge.mk' 0 1 false]
  permutation := Equiv.refl _
}
#guard clauseIdentity.verifyDominationFull == false

private def clauseSwap01 : SymBreakClause 3 := {
  literals := [SignedEdge.mk' 0 1 true]
  permutation := Equiv.swap 0 1
}
#guard clauseSwap01.verifyDominationFull == false

private def clauseSwapBadPrefix : SymBreakClause 3 := {
  literals := [SignedEdge.mk' 1 2 true]
  permutation := Equiv.swap 0 1
}
#guard clauseSwapBadPrefix.verifyDominationFull == false

private def clauseSwapValid : SymBreakClause 3 := {
  literals := [SignedEdge.mk' 0 2 false, SignedEdge.mk' 1 2 true]
  permutation := Equiv.swap 0 1
}
#guard clauseSwapValid.verifyDominationFull == true

end LeanSMS
