/-
  LeanSMS - Triangle-Free Encoding
  Direct forbidding clauses for triangles (no auxiliary variables)
-/

import LeanSMS.Core.Constraint

namespace LeanSMS

namespace Encode

/-- Generate all 3-tuples (i, j, k) with i < j < k -/
def triangles (n : Nat) : List (Fin n × Fin n × Fin n) :=
  List.flatten <| (List.finRange n).map fun i =>
    List.flatten <| (List.finRange n).filterMap fun j =>
      if _h : i < j then
        some <| (List.finRange n).filterMap fun k =>
          if _h' : j < k then some (i, j, k) else none
      else none

/-- Forbid a single triangle: ¬(e_ij ∧ e_jk ∧ e_ik)
    Equivalent to clause: (¬e_ij ∨ ¬e_jk ∨ ¬e_ik) -/
def forbidTriangleClause (i j k : Fin n) (hij : i < j) (hjk : j < k) : Clause (PropVar n) :=
  let hik : i < k := Nat.lt_trans hij hjk
  [ Literal.neg (.edge i j hij),
    Literal.neg (.edge j k hjk),
    Literal.neg (.edge i k hik) ]

/-- Encode triangle-free constraint: forbid all triangles -/
def encodeTriangleFree (n : Nat) : CNF (PropVar n) :=
  (triangles n).filterMap fun (i, j, k) =>
    if h1 : i < j then
      if h2 : j < k then
        some (forbidTriangleClause i j k h1 h2)
      else none
    else none

end Encode

end LeanSMS
