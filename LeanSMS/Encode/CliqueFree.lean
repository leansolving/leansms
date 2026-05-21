/-
  LeanSMS - Clique-Free Encodings
  Forbidding clauses for k-cliques (generalizes triangle-free)
-/

import LeanSMS.Core.Constraint

namespace LeanSMS

namespace Encode

/-- Generate all k-cliques as lists of vertices -/
def cliques (n k : Nat) : List (List (Fin n)) :=
  go k (List.finRange n) []
where
  go : Nat → List (Fin n) → List (Fin n) → List (List (Fin n))
  | 0, _, acc => [acc.reverse]
  | _+1, [], _ => []
  | k+1, v::vs, acc => go k vs (v::acc) ++ go (k+1) vs acc

/-- Get all edges in a clique (pairs with i < j) -/
def cliqueEdges (vs : List (Fin n)) : List (Fin n × Fin n) :=
  List.flatten <| vs.mapIdx fun idx v =>
    (vs.drop (idx + 1)).filterMap fun w =>
      if _h : v < w then some (v, w) else
      if _h : w < v then some (w, v) else none

/-- Forbid a k-clique: at least one edge must be absent -/
def forbidCliqueClause (vs : List (Fin n)) : Clause (PropVar n) :=
  (cliqueEdges vs).filterMap fun (i, j) =>
    if h : i < j then some (Literal.neg (.edge i j h)) else none

/-- Encode clique-free constraint -/
def encodeCliqueFree (n k : Nat) : CNF (PropVar n) :=
  (cliques n k).map forbidCliqueClause

end Encode

end LeanSMS
