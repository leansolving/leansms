/-
  LeanSMS - Sequential Counter Encoding
  Encodes "at most k of n" cardinality constraints (Sinz 2005)

  Reference implementation: pysms/counters.py:seqCounter
  https://github.com/markirch/sat-modulo-symmetries
-/

import LeanSMS.Core.CNF

namespace LeanSMS.Encode

open LeanSMS

-- We need Inhabited instance for PropVar to use array indexing with !
instance : Inhabited (PropVar n) := ⟨.aux 0⟩

/-! ## Counter Variable Indexing

The sequential counter uses auxiliary variables s[i,j] with the semantic meaning:
  s[i,j] = true  iff  at least j+1 of {x₀,...,xᵢ} are true

SMS convention (0-indexed):
- Row 0, col 0: reuses input variable x₀
- Row 0, col > 0: virtual, forced false via unit clauses
- Row i (i > 0): uses auxiliary variables
-/

/-- Counter variable s[i,j] meaning "at least j+1 of {x₀,...,xᵢ} are true" -/
structure CounterVar where
  row : Nat    -- i: 0 to n-1
  col : Nat    -- j: 0 to k-1
  deriving Repr, DecidableEq

/-- Flatten counter variable to auxiliary index.-/
def CounterVar.toAuxIndex (cv : CounterVar) (k : Nat) : Nat :=
  (cv.row - 1) * k + cv.col

/-- Number of auxiliary variables needed.
    For n inputs and bound k: (n-1)*k aux vars for rows 1..n-1 -/
def seqCounterAuxCount (inputCount k : Nat) : Nat :=
  if k = 0 ∨ inputCount ≤ 1 then 0
  else (inputCount - 1) * k

/-! ## Clause Generation -/

/-- Helper to get counter variable at (row, col).
    This matches the pysms/counters.py indexing scheme:
    - Row 0 col 0: reuse vars[0]
    - Row 0 col > 0: use aux vars at auxOffset + col - 1
    - Row > 0: use aux vars at auxOffset + (k-1) + (row-1)*k + col -/
def getCounterVarAux (n : Nat) (vars : Array (PropVar n)) (k auxOffset row col : Nat) : PropVar n :=
  if row = 0 then
    if col = 0 then vars[0]!
    else PropVar.aux (auxOffset + col - 1)
  else
    PropVar.aux (auxOffset + (k - 1) + (row - 1) * k + col)

/-- Generate base clauses for sequential counter (init + transfer).
    These define the counter semantics wo/ enforcing any bound.

    Parameters:
    - n: Graph size (for PropVar type)
    - vars: Input variables to count
    - k: Counter size (counts up to k)
    - auxOffset: Starting index for auxiliary variables
-/
def seqCounterBaseClauses (n : Nat) (vars : Array (PropVar n)) (k auxOffset : Nat) :
    CNF (PropVar n) :=
  let numVars := vars.size
  if numVars = 0 ∨ k = 0 then []
  else
    let getCV := getCounterVarAux n vars k auxOffset
    let row0ColAux := fun (col : Nat) => PropVar.aux (auxOffset + col - 1)

    -- Init clauses: force counterVars[0][j] = false for j ≥ 1
    let initClauses : CNF (PropVar n) :=
      (List.range (k - 1)).map fun j =>
        [Literal.neg (row0ColAux (j + 1))]

    -- Transfer clauses for each row transition 0→1, 1→2, ..., (n-2)→(n-1)
    let transferClauses : CNF (PropVar n) :=
      (List.range (numVars - 1)).flatMap fun i =>
        let xi1 := vars[i + 1]!  -- x_{i+1}

        -- c1: ¬x_{i+1} ∨ counterVars[i+1][0]
        let c1 := [Literal.neg xi1, Literal.pos (getCV (i + 1) 0)]

        -- Clauses for each j in 0..k-1
        let jClauses := (List.range k).flatMap fun j =>
          let prevCV := getCV i j
          let currCV := getCV (i + 1) j

          -- c2: ¬counterVars[i][j] ∨ counterVars[i+1][j] (monotonicity)
          let c2 := [Literal.neg prevCV, Literal.pos currCV]

          -- c3: counterVars[i][j] ∨ vars[i+1] ∨ ¬counterVars[i+1][j] (exactness)
          let c3 := [Literal.pos prevCV, Literal.pos xi1, Literal.neg currCV]

          -- Increment clauses (only if j < k-1)
          let incClauses :=
            if j < k - 1 then
              let nextCV := getCV (i + 1) (j + 1)
              -- c4: ¬counterVars[i][j] ∨ ¬x_{i+1} ∨ counterVars[i+1][j+1]
              let c4 := [Literal.neg prevCV, Literal.neg xi1, Literal.pos nextCV]
              -- c5: counterVars[i][j] ∨ ¬counterVars[i+1][j+1]
              let c5 := [Literal.pos prevCV, Literal.neg nextCV]
              [c4, c5]
            else
              []

          [c2, c3] ++ incClauses

        [c1] ++ jClauses

    initClauses ++ transferClauses

/-- Generate overflow clauses for "at most k" constraint.
    pysms lines 41-43: if atMost: clauses.append([-counterVariables[i][atMost - 1], -variables[i + 1]]) -/
def seqCounterOverflowClauses (n : Nat) (vars : Array (PropVar n)) (k auxOffset : Nat) :
    CNF (PropVar n) :=
  let numVars := vars.size
  if numVars = 0 ∨ k = 0 then []
  else
    let getCV := getCounterVarAux n vars k auxOffset
    (List.range (numVars - 1)).map fun i =>
      let prevCVk := getCV i (k - 1)
      let xi1 := vars[i + 1]!
      [Literal.neg prevCVk, Literal.neg xi1]

/-- Generate all clauses for sequential counter encoding of "at most k".
    This is base clauses + overflow clauses.
    Equivalent to pysms seqCounter with atMost=k.
-/
def seqCounterClausesAux (n : Nat) (vars : Array (PropVar n)) (k auxOffset : Nat) :
    CNF (PropVar n) :=
  seqCounterBaseClauses n vars k auxOffset ++ seqCounterOverflowClauses n vars k auxOffset

/-- Wrapper that takes List instead of Array -/
def seqCounterClauses (n : Nat) (vars : List (PropVar n)) (k auxOffset : Nat) :
    CNF (PropVar n) :=
  seqCounterClausesAux n vars.toArray k auxOffset

/-! ## Main Entry Point -/

/-- Encode "at most k of vars are true" using sequential counter.
    Returns (CNF, number of auxiliary variables used). -/
def encodeAtMostK (n : Nat) (vars : List (PropVar n)) (k : Nat)
    (auxOffset : Nat := 0) : CNF (PropVar n) × Nat :=
  if k = 0 then
    -- At most 0 true means all must be false
    (vars.map fun v => [Literal.neg v], 0)
  else if vars.length ≤ k then
    -- At most k of n where k ≥ n is trivially satisfiable
    ([], 0)
  else if vars.length = 0 then
    -- No variables, trivially satisfiable
    ([], 0)
  else
    -- Full sequential counter encoding
    -- Aux vars: (k-1) for row 0 cols 1..k-1, plus (n-1)*k for rows 1..n-1
    let auxCount := (k - 1) + (vars.length - 1) * k
    (seqCounterClauses n vars k auxOffset, auxCount)

/-- Convenient version that just returns the CNF -/
def encodeAtMostK' (n : Nat) (vars : List (PropVar n)) (k : Nat)
    (auxOffset : Nat := 0) : CNF (PropVar n) :=
  (encodeAtMostK n vars k auxOffset).1

/-- Encode "at least k of vars are true".
    Matches pysms seqCounter with atLeast=k (NO overflow clauses).
    Uses base counter clauses + unit clause forcing counterVars[n-1][k-1] = true.
    pysms line 45: clauses.append([+counterVariables[n - 1][atLeast - 1]]) -/
def encodeAtLeastK (n : Nat) (vars : List (PropVar n)) (k : Nat)
    (auxOffset : Nat := 0) : CNF (PropVar n) × Nat :=
  if k = 0 then
    -- At least 0 is trivially satisfiable
    ([], 0)
  else if k > vars.length then
    -- At least k of n where k > n is unsatisfiable
    ([[]], 0)
  else if k = vars.length then
    -- At least n of n means all must be true
    (vars.map fun v => [Literal.pos v], 0)
  else
    -- Build sequential counter for counting up to k (base clauses only, no overflow!)
    -- Then add unit clause: counterVars[n-1][k-1] must be true
    let varArray := vars.toArray
    let numVars := vars.length

    -- Final counter var for (n-1, k-1) is at:
    -- auxOffset + (k-1) + (numVars-2)*k + (k-1)
    let finalCV := PropVar.aux (auxOffset + (k - 1) + (numVars - 2) * k + (k - 1))

    -- Use seqCounterBaseClauses (NOT seqCounterClausesAux which includes overflow)
    let baseClauses := seqCounterBaseClauses n varArray k auxOffset
    let atLeastClause : Clause (PropVar n) := [Literal.pos finalCV]

    let auxCount := (k - 1) + (numVars - 1) * k
    (baseClauses ++ [atLeastClause], auxCount)

/-- Encode "exactly k of vars are true".
    Matches pysms seqCounter with atMost=k AND atLeast=k.
    Uses base counter clauses + overflow clauses + atLeast unit clause. -/
def encodeExactlyK (n : Nat) (vars : List (PropVar n)) (k : Nat)
    (auxOffset : Nat := 0) : CNF (PropVar n) × Nat :=
  if k = 0 then
    -- Exactly 0 means all must be false
    (vars.map fun v => [Literal.neg v], 0)
  else if k > vars.length then
    -- Exactly k of n where k > n is unsatisfiable
    ([[]], 0)
  else if k = vars.length then
    -- Exactly n of n means all must be true
    (vars.map fun v => [Literal.pos v], 0)
  else
    -- Build full sequential counter with overflow + atLeast clause
    let varArray := vars.toArray
    let numVars := vars.length

    let finalCV := PropVar.aux (auxOffset + (k - 1) + (numVars - 2) * k + (k - 1))

    -- Use seqCounterClausesAux (base + overflow) plus atLeast clause
    let allClauses := seqCounterClausesAux n varArray k auxOffset
    let atLeastClause : Clause (PropVar n) := [Literal.pos finalCV]

    let auxCount := (k - 1) + (numVars - 1) * k
    (allClauses ++ [atLeastClause], auxCount)


end LeanSMS.Encode
