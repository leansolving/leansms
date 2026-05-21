/-  Parses SMS symmetry-breaking clause JSON into `SymBreakClause n`. -/

import Lean.Data.Json
import LeanSMS.Core.SymBreakClause
import Mathlib.Data.List.Nodup
import Mathlib.Data.Fintype.EquivFin

namespace LeanSMS.Parse

open Lean (Json)

def ValidPermArray (n : Nat) (arr : Array Nat) : Prop :=
  arr.size = n ∧
  (∀ i : Fin arr.size, arr[i] < n) ∧
  ∀ j : Fin n, ∃ i : Fin arr.size, arr[i] = j.val

instance (n : Nat) (arr : Array Nat) : Decidable (ValidPermArray n arr) := by
  unfold ValidPermArray; infer_instance

lemma ValidPermArray.nodup {n : Nat} {arr : Array Nat} (h : ValidPermArray n arr) :
    arr.toList.Nodup := by
  obtain ⟨hsize, hbounds, hsurj⟩ := h
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  simp only [Array.length_toList] at hi hj
  simp only at heq
  have hi' : i < arr.size := hi
  have hj' : j < arr.size := hj
  rw [Array.getElem_toList hi', Array.getElem_toList hj'] at heq
  let f : Fin arr.size → Fin n := fun i => ⟨arr[i], hbounds i⟩
  have hf_surj : Function.Surjective f := by
    intro j
    obtain ⟨i, hi⟩ := hsurj j
    exact ⟨i, Fin.ext hi⟩
  have hf_inj : Function.Injective f := by
    have hbij : Function.Bijective f := by
      rw [Fintype.bijective_iff_surjective_and_card]
      exact ⟨hf_surj, by simp [Fintype.card_fin, hsize]⟩
    exact hbij.1
  have heq' : f ⟨i, hi'⟩ = f ⟨j, hj'⟩ := Fin.ext heq
  have hinj := hf_inj heq'
  simp only [Fin.mk.injEq] at hinj
  ext
  exact hinj

lemma findIdx_lt_of_valid {n : Nat} {arr : Array Nat} (hvalid : ValidPermArray n arr)
    (j : Fin n) : arr.findIdx (· == j.val) < n := by
  obtain ⟨hsize, _, hsurj⟩ := hvalid
  obtain ⟨i, hi⟩ := hsurj j
  have hlt : arr.findIdx (· == j.val) < arr.size := by
    apply Array.findIdx_lt_size_of_exists
    exact ⟨arr[i], Array.getElem_mem i.isLt, by simp [hi]⟩
  omega

lemma left_inv_of_valid {n : Nat} {arr : Array Nat} (hvalid : ValidPermArray n arr)
    (hsize : arr.size = n) (i : Fin n) :
    arr.findIdx (· == arr[i.val]'(hsize ▸ i.isLt)) = i.val := by
  have hi : i.val < arr.size := hsize ▸ i.isLt
  rw [Array.findIdx_eq hi]
  constructor
  · simp
  · intro j hji
    simp only [beq_eq_false_iff_ne, ne_eq]
    have hnd := hvalid.nodup
    rw [List.nodup_iff_injective_getElem] at hnd
    intro heq
    have hj : j < arr.size := Nat.lt_trans hji hi
    have hj_len : j < arr.toList.length := by simp only [Array.length_toList]; exact hj
    have hi_len : i.val < arr.toList.length := by simp only [Array.length_toList]; exact hi
    let fj : Fin arr.toList.length := ⟨j, hj_len⟩
    let fi : Fin arr.toList.length := ⟨i.val, hi_len⟩
    have heq' : arr.toList[fj.val] = arr.toList[fi.val] := by
      rw [Array.getElem_toList hj, Array.getElem_toList hi]; exact heq
    have hinj : fj = fi := hnd heq'
    have : j = i.val := congrArg Fin.val hinj
    omega

lemma right_inv_of_valid {n : Nat} {arr : Array Nat} (hvalid : ValidPermArray n arr)
    (hsize : arr.size = n) (j : Fin n) :
    let idx := arr.findIdx (· == j.val)
    let hidx : idx < arr.size := hsize ▸ findIdx_lt_of_valid hvalid j
    arr[idx]'hidx = j.val := by
  have hidx : arr.findIdx (· == j.val) < arr.size := hsize ▸ findIdx_lt_of_valid hvalid j
  have h := Array.findIdx_getElem (w := hidx)
  simp only [beq_iff_eq] at h
  exact h

def polarityFromJSON (sign : Int) : Except String Bool :=
  if sign == 1 then .ok true
  else if sign == -1 then .ok false
  else .error s!"Invalid literal sign {sign}: must be 1 or -1"

def parseSignedEdge (n : Nat) (js : Json) : Except String (SignedEdge n) := do
  let arr ← js.getArr?
  if arr.size != 3 then
    .error s!"Literal array must have 3 elements, got {arr.size}"
  else
    let signJs := arr[0]!
    let uJs := arr[1]!
    let vJs := arr[2]!

    let sign ← signJs.getInt?
    let uVal ← uJs.getNat?
    let vVal ← vJs.getNat?

    let (uNorm, vNorm) := if uVal < vVal then (uVal, vVal) else (vVal, uVal)

    if h_u : uNorm >= n then
      .error s!"Vertex {uNorm} out of bounds for n={n}"
    else if h_v : vNorm >= n then
      .error s!"Vertex {vNorm} out of bounds for n={n}"
    else if h_uv : uNorm >= vNorm then
      .error s!"Internal error: edge normalization failed ({uNorm},{vNorm})"
    else
      let u : Fin n := ⟨uNorm, Nat.lt_of_not_le h_u⟩
      let v : Fin n := ⟨vNorm, Nat.lt_of_not_le h_v⟩
      let polarity ← polarityFromJSON sign
      .ok {
        u := u
        v := v
        h := Nat.lt_of_not_le h_uv
        polarity := polarity
      }

def isValidPermutation (arr : Array Nat) (n : Nat) : Bool :=
  if arr.size != n then false
  else
    let inBounds := arr.all (· < n)
    if !inBounds then false
    else
      let sorted := arr.qsort (· < ·)
      sorted == (Array.range n)

def mkPermutation (n : Nat) (arr : Array Nat) : Equiv.Perm (Fin n) :=
  if hsize : arr.size = n then
    if hvalid : ValidPermArray n arr then
      { toFun := fun i =>
          let val := arr[i.val]'(hsize ▸ i.isLt)
          ⟨val, hvalid.2.1 ⟨i.val, hsize ▸ i.isLt⟩⟩
        invFun := fun j =>
          let idx := arr.findIdx (· == j.val)
          ⟨idx, findIdx_lt_of_valid hvalid j⟩
        left_inv := fun i => by
          simp only
          ext
          exact left_inv_of_valid hvalid hsize i
        right_inv := fun j => by
          simp only
          ext
          exact right_inv_of_valid hvalid hsize j
      }
    else
      1
  else
    1

def parsePermutation (n : Nat) (js : Json) : Except String (Equiv.Perm (Fin n)) := do
  let arr ← js.getArr?
  if arr.size != n then
    throw s!"Permutation array size {arr.size} doesn't match n={n}"

  let mut vals : Array Nat := #[]
  for i in [:n] do
    let jsonVal := arr[i]!
    let val ← jsonVal.getNat?
    vals := vals.push val

  if !isValidPermutation vals n then
    throw s!"Invalid permutation: not a bijection on [0..{n-1}]"

  return mkPermutation n vals

def parseSymBreakClause (n : Nat) (js : Json) : Except String (SymBreakClause n) := do
  let arr ← js.getArr?
  if arr.size != 2 then
    .error s!"Clause entry must have 2 elements [literals, perm], got {arr.size}"
  else
    let literalsJs := arr[0]!
    let permJs := arr[1]!

    let literalsArr ← literalsJs.getArr?
    let mut lits : List (SignedEdge n) := []
    for litJs in literalsArr do
      let se ← parseSignedEdge n litJs
      lits := se :: lits
    let finalLits := lits.reverse

    let perm ← parsePermutation n permJs

    .ok {
      literals := finalLits
      permutation := perm
    }

def parseSymBreakJSON (n : Nat) (jsonStr : String) : Except String (List (SymBreakClause n)) := do
  let json ← Json.parse jsonStr
  match json.getObjVal? "sym_clauses" with
  | .error e => .error s!"Missing or invalid 'sym_clauses' field: {e}"
  | .ok clausesJson =>
    let clausesArr ← clausesJson.getArr?
    let mut clauses : List (SymBreakClause n) := []
    for clauseJs in clausesArr do
      let clause ← parseSymBreakClause n clauseJs
      clauses := clause :: clauses
    .ok clauses.reverse

end LeanSMS.Parse
