/-
  LeanSMS - CNF Representation
  Uses Std.Sat.CNF types for compatibility with Lean's verified LRAT checker
-/

import LeanSMS.Core.PropVar
import Std

namespace LeanSMS

universe u

/-! ## CNF Types (using Lean's Std.Sat.CNF) -/

/-- Literal type from Std.Sat -/
abbrev Literal (α : Type u) := Std.Sat.Literal α

/-- Clause type from Std.Sat -/
abbrev Clause (α : Type u) := Std.Sat.CNF.Clause α

/-- CNF type from Std.Sat -/
abbrev CNF (α : Type u) := Std.Sat.CNF α

/-! ## Literal operations -/

namespace Literal

variable {α : Type u}

/-- Create a positive literal -/
def pos (v : α) : Literal α := (v, true)

/-- Create a negative literal -/
def neg (v : α) : Literal α := (v, false)

/-- Evaluate a literal under an assignment (uses Std semantics: a v == polarity) -/
def eval (a : α → Bool) (l : Literal α) : Bool :=
  a l.1 == l.2

/-- The variable of a literal -/
def var (l : Literal α) : α := l.1

/-- The polarity of a literal -/
def polarity (l : Literal α) : Bool := l.2

/-- Negate a literal -/
def negate (l : Literal α) : Literal α := (l.1, !l.2)

end Literal

/-! ## Clause operations -/

namespace Clause

variable {α : Type u}

/-- Evaluate a clause (disjunction) under an assignment.
    Uses our Literal.eval which matches Std's semantics (a v == polarity). -/
def eval (a : α → Bool) (c : Clause α) : Bool :=
  c.any (Literal.eval a)

/-- Our eval matches Std.Sat.CNF.Clause.eval -/
theorem eval_eq_std (a : α → Bool) (c : Clause α) :
    eval a c = Std.Sat.CNF.Clause.eval a c := by
  unfold eval Std.Sat.CNF.Clause.eval Literal.eval
  rfl

/-- A variable occurs in a clause -/
def Mem (v : α) (c : Clause α) : Prop :=
  (v, true) ∈ c ∨ (v, false) ∈ c

end Clause

/-! ## CNF operations -/

namespace CNF

variable {α : Type u}

/-- Empty CNF (always satisfiable) -/
def empty : CNF α := []

/-- Evaluate a CNF formula (conjunction) under an assignment -/
def eval (a : α → Bool) (f : CNF α) : Bool :=
  f.all (Clause.eval a)

/-- Our eval matches Std.Sat.CNF.eval -/
theorem eval_eq_std (a : α → Bool) (f : CNF α) :
    eval a f = Std.Sat.CNF.eval a f := by
  simp only [eval, Std.Sat.CNF.eval]
  induction f with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.all_cons]
    rw [Clause.eval_eq_std, ih]

/-- A CNF is satisfied by assignment a -/
def Sat (a : α → Bool) (f : CNF α) : Prop :=
  eval a f = true

/-- A CNF is unsatisfiable -/
def Unsat (f : CNF α) : Prop :=
  ∀ a, eval a f = false

/-- Our Unsat matches Std.Sat.CNF.Unsat -/
theorem unsat_iff_std (f : CNF α) : Unsat f ↔ Std.Sat.CNF.Unsat f := by
  unfold Unsat Std.Sat.CNF.Unsat
  simp only [eval_eq_std]

/-- A variable occurs in a CNF -/
def Mem (v : α) (f : CNF α) : Prop :=
  ∃ c ∈ f, Clause.Mem v c

/-- Concatenate two CNFs -/
def append (f1 f2 : CNF α) : CNF α := f1 ++ f2

instance : Append (CNF α) := ⟨append⟩

end CNF

/-! ## DIMACS conversion -/

namespace DIMACS

/-- Convert a literal to DIMACS format (signed integer).
    Internal: 0-indexed variables (0..n-1)
    Output: 1-indexed variables (1..n) per DIMACS convention
    positive polarity = (var+1), negative polarity = -(var+1) -/
def litToDimacs (l : Literal Nat) : Int :=
  let v : Int := (l.1 : Int) + 1  -- shift 0-indexed to 1-indexed
  if l.2 then v else -v

/-- Convert a clause to DIMACS format (space-separated integers ending with 0) -/
def clauseToString (c : Clause Nat) : String :=
  let lits := c.map fun l => toString (litToDimacs l)
  String.intercalate " " lits ++ " 0"

/-- Find the maximum variable index in a CNF (0-indexed internally) -/
def maxVar (f : CNF Nat) : Nat :=
  f.foldl (fun acc c => c.foldl (fun acc' l => max acc' l.1) acc) 0

/-- Convert CNF to DIMACS string.
    CNF uses 0-indexed vars internally; DIMACS header reports 1-indexed count. -/
def toDimacs (f : CNF Nat) : String :=
  let maxIdx := maxVar f
  -- DIMACS numVars = max 1-indexed var = maxIdx + 1 (if non-empty)
  let numVars := if f.isEmpty then 0 else maxIdx + 1
  let numClauses := f.length
  let header := s!"p cnf {numVars} {numClauses}"
  let clauseLines := f.map clauseToString
  String.intercalate "\n" (header :: clauseLines)

/-- Write CNF to file -/
def writeToFile (f : CNF Nat) (filename : String) : IO Unit := do
  IO.FS.writeFile filename (toDimacs f)

end DIMACS

/-! ## Assignment semantics (PropVar-based) -/

/-- Assignment over PropVars for n-vertex graphs -/
def Assignment (n : Nat) := PropVar n → Bool

namespace Assignment

/-- Convert Assignment (PropVar n → Bool) to (Nat → Bool) for CNF evaluation -/
def toNatAssignment (σ : Assignment n) : Nat → Bool := fun v =>
  -- Decode DIMACS variable v back to PropVar if possible
  -- For edge variables 1..edgeVarCount n, we need to find the corresponding edge
  -- This is complex; instead, we'll work with the encoding-specific semantics
  false  -- placeholder; actual implementation in encoding proofs

/-- Evaluate a clause under a PropVar assignment -/
def evalClause (σ : Assignment n) (c : Clause (PropVar n)) : Bool :=
  Clause.eval σ c

/-- Evaluate a CNF under a PropVar assignment -/
def evalCNF (σ : Assignment n) (f : CNF (PropVar n)) : Bool :=
  CNF.eval σ f

/-- A CNF (over PropVars) is satisfiable -/
def Satisfiable (f : CNF (PropVar n)) : Prop :=
  ∃ σ : Assignment n, evalCNF σ f = true

/-- Two assignments agree on all edge variables -/
def agreeOnEdges (σ₁ σ₂ : Assignment n) : Prop :=
  ∀ i j (h : i < j), σ₁ (.edge i j h) = σ₂ (.edge i j h)

end Assignment

/-! ## PropVar to DIMACS Nat conversion for encodings -/

/-- Convert a literal over PropVar to a literal over Nat (DIMACS variable numbers) -/
def propLitToNatLit (n : Nat) (l : Literal (PropVar n)) : Literal Nat :=
  (l.1.toDIMACS n, l.2)

/-- Convert a clause over PropVar to a clause over Nat -/
def propClauseToNatClause (n : Nat) (c : Clause (PropVar n)) : Clause Nat :=
  c.map (propLitToNatLit n)

/-- Convert a CNF over PropVar to a CNF over Nat -/
def propCNFToNatCNF (n : Nat) (f : CNF (PropVar n)) : CNF Nat :=
  f.map (propClauseToNatClause n)

/-! ## LRAT Proof Checking -/

namespace LRAT

open Std.Tactic.BVDecide.LRAT in
/-- Load an LRAT proof from a file -/
def loadProof (path : System.FilePath) : IO (Array IntAction) :=
  loadLRATProof path

open Std.Tactic.BVDecide.LRAT in
/-- Parse an LRAT proof from bytes -/
def parseProof (bytes : ByteArray) : Except String (Array IntAction) :=
  parseLRATProof bytes

/-- Perform sanity checks on proof and CNF before verification.
    Returns error message if checks fail, none if all checks pass. -/
def verifySanity (proof : Array Std.Tactic.BVDecide.LRAT.IntAction) (cnf : CNF Nat) : Option String :=
  -- Check: proof is not empty
  if proof.isEmpty then
    some "LRAT proof is empty"
  -- Check: CNF has clauses (empty CNF would be trivially SAT, not UNSAT)
  else if cnf.isEmpty then
    some "CNF is empty (trivially satisfiable)"
  -- Check: no clause has more than 10 million literals (sanity bound)
  else if cnf.any (fun clause => clause.length > 10000000) then
    some "CNF contains clause with more than 10 million literals"
  -- Check: number of clauses is reasonable (< 100 million)
  else if cnf.length > 100000000 then
    some "CNF has more than 100 million clauses"
  else
    none

open Std.Tactic.BVDecide.LRAT in
/-- Check that an LRAT proof certifies UNSAT for the given CNF -/
def checkProof (proof : Array IntAction) (cnf : CNF Nat) : Bool :=
  check proof cnf

/-- Check proof with sanity checks. Returns false if sanity checks fail. -/
def checkProofSafe (proof : Array Std.Tactic.BVDecide.LRAT.IntAction) (cnf : CNF Nat) : Bool :=
  match verifySanity proof cnf with
  | some _err => false  -- Sanity check failed
  | none => checkProof proof cnf

open Std.Tactic.BVDecide.LRAT in
/-- Soundness theorem: if checkProof returns true, the CNF is unsatisfiable -/
theorem checkProof_sound (proof : Array IntAction) (cnf : CNF Nat) :
    checkProof proof cnf = true → CNF.Unsat cnf := by
  intro h
  rw [CNF.unsat_iff_std]
  exact check_sound proof cnf h

/-- LRAT certificate for unsatisfiability -/
structure UnsatCertificate where
  /-- The CNF formula -/
  cnf : CNF Nat
  /-- The LRAT proof -/
  proof : Array Std.Tactic.BVDecide.LRAT.IntAction
  /-- Verification that the proof is valid -/
  valid : checkProof proof cnf = true

/-- An UnsatCertificate proves that its CNF is unsatisfiable -/
theorem UnsatCertificate.unsat (cert : UnsatCertificate) : CNF.Unsat cert.cnf :=
  checkProof_sound cert.proof cert.cnf cert.valid

/-- Verify LRAT proof from file and return certificate if valid -/
def verifyFromFile (cnf : CNF Nat) (proofPath : System.FilePath) : IO (Option UnsatCertificate) := do
  let proof ← loadProof proofPath
  if h : checkProof proof cnf = true then
    return some ⟨cnf, proof, h⟩
  else
    return none

/-- Verify LRAT proof from file with sanity checks.
    Returns detailed error message if verification fails. -/
def verifyFromFileSafe (cnf : CNF Nat) (proofPath : System.FilePath) : IO (Except String UnsatCertificate) := do
  let proof ← loadProof proofPath

  -- Perform sanity checks first
  match verifySanity proof cnf with
  | some errMsg =>
    return .error s!"Sanity check failed: {errMsg}"
  | none =>
    -- Sanity checks passed, proceed with verification
    if h : checkProof proof cnf = true then
      return .ok ⟨cnf, proof, h⟩
    else
      return .error "LRAT verification failed: proof does not certify UNSAT"

end LRAT

end LeanSMS
