/-
  LeanSMS - Cages Problem Completeness Proof

  Proves that the cages encoding is complete: if a graph is k-regular with girth ≥ g,
  then there exists an extended assignment satisfying the CNF.

  The encoding uses three parts with non-overlapping aux var ranges:
  1. Girth: aux vars in [0, girthAuxEnd)
  2. MaxDegree: aux vars in [girthAuxEnd, girthAuxEnd + maxAuxCount)
  3. MinDegree: aux vars in [girthAuxEnd + maxAuxCount, ...)
-/

import LeanSMS.Encode.Cages
import LeanSMS.Encode.DegreeConstraintsProof
import LeanSMS.Encode.GirthConstraintsProof
import Mathlib.Tactic.Linarith

namespace LeanSMS.Encode

open LeanSMS

/-! ## Helper lemmas for fold .2 component -/

/-- The .2 component of encodeMaxDegree_fold is independent of the init accumulator -/
lemma encodeMaxDegree_fold_snd_init_indep (n d : Nat) (vs : List (Fin n))
    (init1 init2 : CNF (PropVar n)) (auxOffset : Nat) :
    (encodeMaxDegree_fold n d vs init1 auxOffset).2 =
    (encodeMaxDegree_fold n d vs init2 auxOffset).2 := by
  induction vs generalizing init1 init2 auxOffset with
  | nil => rfl
  | cons v vs ih => simp only [encodeMaxDegree_fold]; exact ih _ _ _

/-- The .2 component of encodeMaxDegree_fold is ≥ auxOffset -/
lemma encodeMaxDegree_fold_snd_ge (n d : Nat) (vs : List (Fin n)) (auxOffset : Nat) :
    auxOffset ≤ (encodeMaxDegree_fold n d vs [] auxOffset).2 := by
  induction vs generalizing auxOffset with
  | nil => simp [encodeMaxDegree_fold]
  | cons v vs ih =>
    calc auxOffset ≤ auxOffset + (encodeMaxDegreeVertex n v d auxOffset).2 := Nat.le_add_right _ _
      _ ≤ (encodeMaxDegree_fold n d vs [] (auxOffset + (encodeMaxDegreeVertex n v d auxOffset).2)).2 := ih _
      _ = (encodeMaxDegree_fold n d (v :: vs) [] auxOffset).2 := by
          rw [show (encodeMaxDegree_fold n d (v :: vs) [] auxOffset).2 =
            (encodeMaxDegree_fold n d vs ((encodeMaxDegreeVertex n v d auxOffset).1)
              (auxOffset + (encodeMaxDegreeVertex n v d auxOffset).2)).2 from rfl,
            encodeMaxDegree_fold_snd_init_indep]

/-- encodeMaxDegreeVertex aux count is independent of offset -/
lemma encodeMaxDegreeVertex_snd_offset_indep (n : Nat) (v : Fin n) (d : Nat) (off1 off2 : Nat) :
    (encodeMaxDegreeVertex n v d off1).2 = (encodeMaxDegreeVertex n v d off2).2 := by
  unfold encodeMaxDegreeVertex encodeAtMostK
  simp only
  split_ifs <;> rfl

/-- The .2 component of encodeMaxDegree_fold has offset-additive structure -/
lemma encodeMaxDegree_fold_snd_offset (n d : Nat) (vs : List (Fin n)) (auxOffset : Nat) :
    (encodeMaxDegree_fold n d vs [] auxOffset).2 =
    auxOffset + (encodeMaxDegree_fold n d vs [] 0).2 := by
  induction vs generalizing auxOffset with
  | nil => simp [encodeMaxDegree_fold]
  | cons v vs ih =>
    have heq : (encodeMaxDegreeVertex n v d auxOffset).2 = (encodeMaxDegreeVertex n v d 0).2 :=
      encodeMaxDegreeVertex_snd_offset_indep n v d auxOffset 0
    let vaux := (encodeMaxDegreeVertex n v d 0).2
    have h1 : (encodeMaxDegree_fold n d (v :: vs) [] auxOffset).2 =
        (encodeMaxDegree_fold n d vs [] (auxOffset + vaux)).2 := by
      rw [show (encodeMaxDegree_fold n d (v :: vs) [] auxOffset).2 =
        (encodeMaxDegree_fold n d vs ((encodeMaxDegreeVertex n v d auxOffset).1)
          (auxOffset + (encodeMaxDegreeVertex n v d auxOffset).2)).2 from rfl,
        encodeMaxDegree_fold_snd_init_indep, heq]
    have h0 : (encodeMaxDegree_fold n d (v :: vs) [] 0).2 =
        (encodeMaxDegree_fold n d vs [] vaux).2 := by
      rw [show (encodeMaxDegree_fold n d (v :: vs) [] 0).2 =
        (encodeMaxDegree_fold n d vs ((encodeMaxDegreeVertex n v d 0).1)
          (0 + (encodeMaxDegreeVertex n v d 0).2)).2 from rfl,
        encodeMaxDegree_fold_snd_init_indep, Nat.zero_add]
    rw [h1, ih (auxOffset + vaux), h0, ih vaux]
    omega

/-- Upper bound: aux vars in encodeMaxDegree_fold starting at offset are in [offset, fold.2) -/
lemma aux_in_encodeMaxDegree_fold_bounds {n d : Nat} (vs : List (Fin n)) (auxOffset : Nat)
    (c : Clause (PropVar n)) (hc : c ∈ (encodeMaxDegree_fold n d vs [] auxOffset).1)
    (lit : Literal (PropVar n)) (hlit : lit ∈ c)
    (idx : Nat) (hvar : Literal.var lit = .aux idx) :
    auxOffset ≤ idx ∧ idx < (encodeMaxDegree_fold n d vs [] auxOffset).2 := by
  induction vs generalizing auxOffset with
  | nil => simp only [encodeMaxDegree_fold_nil, List.not_mem_nil] at hc
  | cons v vs ih =>
    rw [encodeMaxDegree_fold_cons] at hc
    simp only [List.mem_append] at hc
    let newOffset := auxOffset + (encodeMaxDegreeVertex n v d auxOffset).2
    rcases hc with hc_v | hc_vs
    · have hvars_edge := vertexEdgeVars_all_edge n v
      unfold encodeMaxDegreeVertex at hc_v
      have ⟨hidx_ge, hidx_lt⟩ := aux_in_encodeAtMostK (vertexEdgeVars n v) d auxOffset
        hvars_edge c hc_v lit hlit idx hvar
      constructor
      · exact hidx_ge
      · calc idx < newOffset := hidx_lt
          _ ≤ (encodeMaxDegree_fold n d vs [] newOffset).2 := encodeMaxDegree_fold_snd_ge n d vs newOffset
          _ = (encodeMaxDegree_fold n d (v :: vs) [] auxOffset).2 := by
              rw [show (encodeMaxDegree_fold n d (v :: vs) [] auxOffset).2 =
                (encodeMaxDegree_fold n d vs ((encodeMaxDegreeVertex n v d auxOffset).1) newOffset).2 from rfl,
                encodeMaxDegree_fold_snd_init_indep]
    · have ⟨hge, hlt⟩ := ih newOffset hc_vs
      constructor
      · exact Nat.le_trans (Nat.le_add_right auxOffset _) hge
      · calc idx < (encodeMaxDegree_fold n d vs [] newOffset).2 := hlt
          _ = (encodeMaxDegree_fold n d (v :: vs) [] auxOffset).2 := by
              rw [show (encodeMaxDegree_fold n d (v :: vs) [] auxOffset).2 =
                (encodeMaxDegree_fold n d vs ((encodeMaxDegreeVertex n v d auxOffset).1) newOffset).2 from rfl,
                encodeMaxDegree_fold_snd_init_indep]

/-! ## Three-way assignment combiner -/

/-- Combine three assignments with disjoint aux var ranges:
    - σ1 provides aux vars in [0, split1)
    - σ2 provides aux vars in [split1, split2)
    - σ3 provides aux vars in [split2, ∞)
    - σ_edges provides edge values -/
def combineAux3 (σ_edges σ1 σ2 σ3 : Assignment n) (split1 split2 : Nat) : Assignment n := fun v =>
  match v with
  | .edge i j h => σ_edges (.edge i j h)
  | .aux idx => if idx < split1 then σ1 (.aux idx)
                else if idx < split2 then σ2 (.aux idx)
                else σ3 (.aux idx)

lemma combineAux3_edge (σ_edges σ1 σ2 σ3 : Assignment n) (split1 split2 : Nat)
    (i j : Fin n) (h : i < j) :
    combineAux3 σ_edges σ1 σ2 σ3 split1 split2 (.edge i j h) = σ_edges (.edge i j h) := rfl

lemma combineAux3_aux_lt1 (σ_edges σ1 σ2 σ3 : Assignment n) (split1 split2 idx : Nat)
    (h : idx < split1) :
    combineAux3 σ_edges σ1 σ2 σ3 split1 split2 (.aux idx) = σ1 (.aux idx) := by
  simp only [combineAux3, h, ↓reduceIte]

lemma combineAux3_aux_mid (σ_edges σ1 σ2 σ3 : Assignment n) (split1 split2 idx : Nat)
    (h1 : split1 ≤ idx) (h2 : idx < split2) :
    combineAux3 σ_edges σ1 σ2 σ3 split1 split2 (.aux idx) = σ2 (.aux idx) := by
  simp only [combineAux3, Nat.not_lt.mpr h1, h2, ↓reduceIte]

lemma combineAux3_aux_ge2 (σ_edges σ1 σ2 σ3 : Assignment n) (split1 split2 idx : Nat)
    (h12 : split1 ≤ split2) (h : split2 ≤ idx) :
    combineAux3 σ_edges σ1 σ2 σ3 split1 split2 (.aux idx) = σ3 (.aux idx) := by
  simp only [combineAux3, Nat.not_lt.mpr (Nat.le_trans h12 h), Nat.not_lt.mpr h, ↓reduceIte]

/-! ## Aux var bounds for girth encoding -/

/-- Helper: if k ≠ l, then the edgeKL expression (if k < l then edge else if l < k then edge else aux 0)
    cannot equal aux idx -/
private lemma edge_var_ne_aux {n : Nat} (k l : Fin n) (idx : Nat) (hl_ne_k : l ≠ k)
    (hvar : (if hkl : k < l then PropVar.edge k l hkl
             else if hlk : l < k then PropVar.edge l k hlk
             else PropVar.aux 0) = PropVar.aux idx) :
    False := by
  split at hvar
  · cases hvar
  · split at hvar
    · cases hvar
    · rename_i hkl hlk
      have heq : k = l := Fin.le_antisymm (Fin.not_lt.mp hlk) (Fin.not_lt.mp hkl)
      exact hl_ne_k heq.symm

/-- Key structural lemma: aux vars in encodePairGirth are in bounded range.
    For g ≤ 4, there are no aux vars (except dummy aux 0 which shouldn't occur with valid trackVerts).
    For g > 4, aux vars are in [auxStart, auxStart + totalAux).

    Note: The dummy aux 0 case (when i = k or j = k for k ∈ trackVerts) doesn't occur when
    trackVerts = reachabilityVertices n i j, because that list filters to k > i and k ≠ j. -/
private lemma aux_in_encodePairGirth_bounds {n g : Nat} (i j : Fin n)
    (trackVerts : List (Fin n)) (auxStart : Nat)
    -- Additional constraints: all k ∈ trackVerts satisfy k > i and k ≠ j
    -- (so initialReached k = edge i k, not aux 0, and edgeJK is a real edge, not aux 0)
    (htrack_gt : ∀ k ∈ trackVerts, i < k)
    (htrack_ne : ∀ k ∈ trackVerts, k ≠ j)
    (c : Clause (PropVar n)) (hc : c ∈ (encodeMinGirthCompactAux.encodePairGirth n g i j trackVerts auxStart).1)
    (lit : Literal (PropVar n)) (hlit : lit ∈ c)
    (idx : Nat) (hvar : Literal.var lit = .aux idx) :
    auxStart ≤ idx ∧ idx < auxStart + (encodeMinGirthCompactAux.encodePairGirth n g i j trackVerts auxStart).2 := by
  unfold encodeMinGirthCompactAux.encodePairGirth at hc
  -- Split on whether numIterations = 0
  by_cases hnum : g - 4 = 0
  · -- g ≤ 4: no aux vars, all literals are edge vars
    simp only [hnum, ↓reduceIte, List.mem_filterMap] at hc
    obtain ⟨k, hk_mem, hc_eq⟩ := hc
    by_cases hij : i < j
    · simp only [hij, ↓reduceDIte, Option.some.injEq] at hc_eq
      subst hc_eq
      cases hlit with
      | head => simp only [Literal.var, Literal.neg] at hvar; cases hvar
      | tail _ hlit' =>
        cases hlit' with
        | head =>
          simp only [Literal.var, Literal.neg] at hvar
          have hne : k ≠ j := htrack_ne k hk_mem
          by_cases hjk : j < k
          · simp only [hjk, ↓reduceDIte] at hvar; cases hvar
          · have hkj : k < j := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hjk) (fun h => hne (Fin.ext h))
            simp only [hjk, hkj, ↓reduceDIte] at hvar; cases hvar
        | tail _ hlit'' =>
          cases hlit'' with
          | head =>
            simp only [Literal.var, Literal.neg] at hvar
            have hik : i < k := htrack_gt k hk_mem
            simp only [hik, ↓reduceDIte] at hvar
            cases hvar
          | tail _ h => cases h
    · simp only [hij, ↓reduceDIte] at hc_eq; cases hc_eq
  · -- numIterations > 0 case: aux vars exist
    simp only [hnum, ↓reduceIte] at hc
    -- Clauses come from iterClauses ++ finalClauses
    simp only [List.mem_append] at hc
    -- Define local abbreviations for readability
    let numIterations := g - 4
    let auxPerIter := trackVerts.length
    have hnum_pos : numIterations > 0 := Nat.pos_of_ne_zero hnum
    rcases hc with hc_iter | hc_final
    · -- c ∈ iterClauses
      obtain ⟨iter, hiter_mem, hc_in_iter⟩ := mem_of_mem_foldl_append _ _ c hc_iter
      have hiter_lt : iter < g - 4 := List.mem_range.mp hiter_mem
      rw [List.mem_flatten] at hc_in_iter
      obtain ⟨innerList, hinnerList_mem, hc_in_inner⟩ := hc_in_iter
      rw [List.mem_mapIdx] at hinnerList_mem
      obtain ⟨kIdx, hkIdx_bound, hinnerList_eq⟩ := hinnerList_mem
      rw [← hinnerList_eq] at hc_in_inner
      rcases List.mem_append.mp hc_in_inner with hc1 | hc2s
      · -- Carryover clause
        simp only [List.mem_singleton] at hc1
        subst hc1
        simp only [List.mem_cons] at hlit
        rcases hlit with rfl | hrfl
        · -- lit = neg reachedPrev
          simp only [Literal.var, Literal.neg] at hvar
          by_cases hiter0 : iter = 0
          · -- iter = 0: edge var
            subst hiter0
            simp only [↓reduceIte] at hvar
            have hkIdx_lt : kIdx < trackVerts.length := hkIdx_bound
            rw [List.getElem?_eq_getElem hkIdx_lt] at hvar
            have hk_mem : trackVerts[kIdx] ∈ trackVerts := List.getElem_mem hkIdx_lt
            have hik : i < trackVerts[kIdx] := htrack_gt _ hk_mem
            simp only [hik, ↓reduceDIte] at hvar
            cases hvar
          · -- iter > 0: aux var
            simp only [hiter0, ↓reduceIte] at hvar
            simp only [PropVar.aux.injEq] at hvar
            subst hvar
            constructor
            · omega
            · simp only [encodeMinGirthCompactAux.encodePairGirth, hnum, ↓reduceIte]
              have hklen : kIdx < trackVerts.length := hkIdx_bound
              have hge1 : iter ≥ 1 := Nat.pos_of_ne_zero hiter0
              have := Nat.mul_le_mul_right trackVerts.length (by omega : iter ≤ g - 4)
              have : (iter - 1) * trackVerts.length + trackVerts.length ≤ iter * trackVerts.length := by
                nlinarith [Nat.mul_le_mul_right trackVerts.length (Nat.le_of_eq (by omega : (iter - 1) + 1 = iter))]
              omega
        · -- lit = pos reachedNew
          rcases hrfl with rfl | hcontra
          · simp only [Literal.var, Literal.pos] at hvar
            have hiter1_pos : iter + 1 ≠ 0 := by omega
            simp only [hiter1_pos, ↓reduceIte] at hvar
            simp only [PropVar.aux.injEq] at hvar
            subst hvar
            constructor
            · omega
            · simp only [encodeMinGirthCompactAux.encodePairGirth, hnum, ↓reduceIte]
              have hklen : kIdx < trackVerts.length := hkIdx_bound
              have hsub : iter + 1 - 1 = iter := by omega
              rw [hsub]
              have := Nat.mul_le_mul_right trackVerts.length (by omega : iter + 1 ≤ g - 4)
              nlinarith
          · simp only [List.not_mem_nil] at hcontra
      · -- Extension clause
        rw [List.mem_flatten] at hc2s
        obtain ⟨extList, hextList_mem, hc_in_ext⟩ := hc2s
        rw [List.mem_mapIdx] at hextList_mem
        obtain ⟨lIdx, hlIdx_bound, hextList_eq⟩ := hextList_mem
        rw [← hextList_eq] at hc_in_ext
        by_cases hleqk : trackVerts[lIdx] = trackVerts[kIdx]
        · simp only [hleqk, ↓reduceIte, List.mem_nil_iff] at hc_in_ext
        · simp only [hleqk, ↓reduceIte] at hc_in_ext
          simp only [List.mem_singleton] at hc_in_ext
          subst hc_in_ext
          simp only [List.mem_cons] at hlit
          rcases hlit with rfl | rfl | hrfl
          · simp only [Literal.var, Literal.neg] at hvar
            exact (edge_var_ne_aux _ _ idx hleqk hvar).elim
          · -- lit = neg reachedL
            simp only [Literal.var, Literal.neg] at hvar
            by_cases hiter0 : iter = 0
            · subst hiter0
              simp only [↓reduceIte] at hvar
              rw [List.getElem?_eq_getElem hlIdx_bound] at hvar
              have hl_mem : trackVerts[lIdx] ∈ trackVerts := List.getElem_mem hlIdx_bound
              have hil : i < trackVerts[lIdx] := htrack_gt _ hl_mem
              simp only [hil, ↓reduceDIte] at hvar
              cases hvar
            · simp only [hiter0, ↓reduceIte, PropVar.aux.injEq] at hvar
              subst hvar
              constructor
              · omega
              · simp only [encodeMinGirthCompactAux.encodePairGirth, hnum, ↓reduceIte]
                have hge1 : iter ≥ 1 := Nat.pos_of_ne_zero hiter0
                have := Nat.mul_le_mul_right trackVerts.length (by omega : iter ≤ g - 4)
                have : (iter - 1) * trackVerts.length + trackVerts.length ≤ iter * trackVerts.length := by
                  nlinarith [Nat.mul_le_mul_right trackVerts.length (Nat.le_of_eq (by omega : (iter - 1) + 1 = iter))]
                omega
          · -- lit = pos reachedNew
            rcases hrfl with rfl | hcontra
            · simp only [Literal.var, Literal.pos] at hvar
              have hiter1_pos : iter + 1 ≠ 0 := by omega
              simp only [hiter1_pos, ↓reduceIte, PropVar.aux.injEq] at hvar
              subst hvar
              constructor
              · omega
              · simp only [encodeMinGirthCompactAux.encodePairGirth, hnum, ↓reduceIte]
                have hsub : iter + 1 - 1 = iter := by omega
                rw [hsub]
                have := Nat.mul_le_mul_right trackVerts.length (by omega : iter + 1 ≤ g - 4)
                nlinarith
            · simp only [List.not_mem_nil] at hcontra
    · -- c ∈ finalClauses
      simp only [List.mem_flatten, List.mem_mapIdx] at hc_final
      obtain ⟨innerList, ⟨kIdx, hkIdx_bound, hinner_eq⟩, hc_mem⟩ := hc_final
      by_cases hij : i < j
      · simp only [hij, ↓reduceDIte] at hinner_eq
        rw [← hinner_eq] at hc_mem
        simp only [List.mem_singleton] at hc_mem
        subst hc_mem
        simp only [List.mem_cons] at hlit
        rcases hlit with rfl | rfl | hrfl
        · simp only [Literal.var, Literal.neg] at hvar
          cases hvar
        · simp only [Literal.var, Literal.neg] at hvar
          have hk_in : trackVerts[kIdx] ∈ trackVerts := List.getElem_mem hkIdx_bound
          have hne : trackVerts[kIdx] ≠ j := htrack_ne trackVerts[kIdx] hk_in
          by_cases hjk : j < trackVerts[kIdx]
          · simp only [hjk, ↓reduceDIte] at hvar; cases hvar
          · have hkj : trackVerts[kIdx] < j := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hjk) (fun h => hne (Fin.ext h))
            simp only [hjk, hkj, ↓reduceDIte] at hvar; cases hvar
        · rcases hrfl with rfl | hcontra
          · simp only [Literal.var, Literal.neg] at hvar
            simp only [PropVar.aux.injEq] at hvar
            subst hvar
            have hlen : kIdx < trackVerts.length := hkIdx_bound
            have hiter_eq : g - 4 = (g - 4 - 1) + 1 := by omega
            constructor
            · omega
            · simp only [encodeMinGirthCompactAux.encodePairGirth, hnum, ↓reduceIte]
              calc auxStart + (g - 4 - 1) * trackVerts.length + kIdx
                  < auxStart + (g - 4 - 1) * trackVerts.length + trackVerts.length := by omega
                _ = auxStart + ((g - 4 - 1) + 1) * trackVerts.length := by ring
                _ = auxStart + (g - 4) * trackVerts.length := by rw [← hiter_eq]
          · simp only [List.not_mem_nil] at hcontra
      · simp only [hij, ↓reduceDIte] at hinner_eq
        rw [← hinner_eq] at hc_mem
        simp only [List.mem_nil_iff] at hc_mem

/-! ### Fold .2 component helpers for aux var bounds -/

/-- The .2 component of the girth fold is independent of the initial clause list -/
private lemma girth_foldl_snd_init_cnf_indep {n g : Nat} (pairs : List (Fin n × Fin n))
    (init1 init2 : CNF (PropVar n)) (initAux auxOffset : Nat) :
    (pairs.foldl
      (fun (accClauses, accAux) (i, j) =>
        let trackVerts := reachabilityVertices n i j
        if trackVerts.isEmpty then (accClauses, accAux)
        else
          let (pc, pa) := encodeMinGirthCompactAux.encodePairGirth n g i j
              trackVerts (auxOffset + accAux)
          (accClauses ++ pc, accAux + pa))
      (init1, initAux)).2 =
    (pairs.foldl
      (fun (accClauses, accAux) (i, j) =>
        let trackVerts := reachabilityVertices n i j
        if trackVerts.isEmpty then (accClauses, accAux)
        else
          let (pc, pa) := encodeMinGirthCompactAux.encodePairGirth n g i j
              trackVerts (auxOffset + accAux)
          (accClauses ++ pc, accAux + pa))
      (init2, initAux)).2 := by
  induction pairs generalizing init1 init2 initAux with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons]
    split_ifs with hp
    · exact ih init1 init2 initAux
    · exact ih _ _ _

/-- The .2 component of the girth fold is monotonically ≥ the initial accAux -/
private lemma girth_foldl_snd_ge {n g : Nat} (pairs : List (Fin n × Fin n))
    (init : CNF (PropVar n)) (initAux auxOffset : Nat) :
    initAux ≤ (pairs.foldl
      (fun (accClauses, accAux) (i, j) =>
        let trackVerts := reachabilityVertices n i j
        if trackVerts.isEmpty then (accClauses, accAux)
        else
          let (pc, pa) := encodeMinGirthCompactAux.encodePairGirth n g i j
              trackVerts (auxOffset + accAux)
          (accClauses ++ pc, accAux + pa))
      (init, initAux)).2 := by
  induction pairs generalizing init initAux with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons]
    split_ifs with hp
    · exact ih init initAux
    · calc initAux
          ≤ initAux + (encodeMinGirthCompactAux.encodePairGirth n g p.1 p.2
              (reachabilityVertices n p.1 p.2) (auxOffset + initAux)).2 := Nat.le_add_right _ _
        _ ≤ _ := ih _ _

/-- The .2 component of the girth fold shifts: fold from k = k + fold from 0 (with adjusted base) -/
private lemma girth_foldl_snd_shift {n g : Nat} (pairs : List (Fin n × Fin n))
    (k auxOffset : Nat) :
    (pairs.foldl
      (fun (accClauses, accAux) (i, j) =>
        let trackVerts := reachabilityVertices n i j
        if trackVerts.isEmpty then (accClauses, accAux)
        else
          let (pc, pa) := encodeMinGirthCompactAux.encodePairGirth n g i j
              trackVerts (auxOffset + accAux)
          (accClauses ++ pc, accAux + pa))
      ([], k)).2 =
    k + (pairs.foldl
      (fun (accClauses, accAux) (i, j) =>
        let trackVerts := reachabilityVertices n i j
        if trackVerts.isEmpty then (accClauses, accAux)
        else
          let (pc, pa) := encodeMinGirthCompactAux.encodePairGirth n g i j
              trackVerts ((auxOffset + k) + accAux)
          (accClauses ++ pc, accAux + pa))
      ([], 0)).2 := by
  suffices h : ∀ (initL initR : CNF (PropVar n)) (aL aR : Nat), aL = k + aR →
      (pairs.foldl
        (fun (accClauses, accAux) (i, j) =>
          let trackVerts := reachabilityVertices n i j
          if trackVerts.isEmpty then (accClauses, accAux)
          else
            let (pc, pa) := encodeMinGirthCompactAux.encodePairGirth n g i j
                trackVerts (auxOffset + accAux)
            (accClauses ++ pc, accAux + pa))
        (initL, aL)).2 =
      k + (pairs.foldl
        (fun (accClauses, accAux) (i, j) =>
          let trackVerts := reachabilityVertices n i j
          if trackVerts.isEmpty then (accClauses, accAux)
          else
            let (pc, pa) := encodeMinGirthCompactAux.encodePairGirth n g i j
                trackVerts ((auxOffset + k) + accAux)
            (accClauses ++ pc, accAux + pa))
        (initR, aR)).2 by
    exact h [] [] k 0 (by omega)
  intro initL initR aL aR hinv
  induction pairs generalizing initL initR aL aR with
  | nil => simp; omega
  | cons p ps ih =>
    simp only [List.foldl_cons]
    split_ifs with hp
    · exact ih initL initR aL aR hinv
    · have hoff : auxOffset + aL = (auxOffset + k) + aR := by omega
      rw [hoff]
      have hinv' : aL + (encodeMinGirthCompactAux.encodePairGirth n g p.1 p.2
            (reachabilityVertices n p.1 p.2) ((auxOffset + k) + aR)).2 =
          k + (aR + (encodeMinGirthCompactAux.encodePairGirth n g p.1 p.2
            (reachabilityVertices n p.1 p.2) ((auxOffset + k) + aR)).2) := by omega
      exact ih _ _ _ _ hinv'

set_option maxHeartbeats 800000 in
/-- Extract which pair generated a clause from the girth fold, with bounds on auxStart.
    Combines clause extraction with the key property that auxStart lies in
    [auxOffset, auxOffset + fold.2). -/
private lemma clause_from_foldl_pair_bounds {n g : Nat}
    (pairs : List (Fin n × Fin n)) (auxOffset : Nat) (clause : Clause (PropVar n))
    (hclause : clause ∈ (pairs.foldl
      (fun (accClauses, accAux) (i, j) =>
        let trackVerts := reachabilityVertices n i j
        if trackVerts.isEmpty then (accClauses, accAux)
        else
          let (pairClauses, pairAux) := encodeMinGirthCompactAux.encodePairGirth n g i j
              trackVerts (auxOffset + accAux)
          (accClauses ++ pairClauses, accAux + pairAux))
      ([], 0)).1) :
    ∃ (m d : Fin n), (m, d) ∈ pairs ∧ ¬(reachabilityVertices n m d).isEmpty ∧
      ∃ auxStart, clause ∈ (encodeMinGirthCompactAux.encodePairGirth n g m d
        (reachabilityVertices n m d) auxStart).1 ∧
      auxOffset ≤ auxStart ∧
      auxStart + (encodeMinGirthCompactAux.encodePairGirth n g m d
        (reachabilityVertices n m d) auxStart).2 ≤
      auxOffset + (pairs.foldl
        (fun (accClauses, accAux) (i, j) =>
          let trackVerts := reachabilityVertices n i j
          if trackVerts.isEmpty then (accClauses, accAux)
          else
            let (pairClauses, pairAux) := encodeMinGirthCompactAux.encodePairGirth n g i j
                trackVerts (auxOffset + accAux)
            (accClauses ++ pairClauses, accAux + pairAux))
        ([], 0)).2 := by
  induction pairs generalizing auxOffset with
  | nil => simp at hclause
  | cons p ps ih =>
    simp only [List.foldl_cons] at hclause
    cases htrack_dec : (reachabilityVertices n p.1 p.2).isEmpty with
    | true =>
      simp only [htrack_dec, ↓reduceIte] at hclause
      simp only [List.foldl_cons, htrack_dec, ↓reduceIte]
      obtain ⟨m, d, hmem, hne, auxStart, hcl, hlo, hhi⟩ := ih auxOffset hclause
      exact ⟨m, d, List.mem_cons_of_mem _ hmem, hne, auxStart, hcl, hlo, hhi⟩
    | false =>
      simp only [htrack_dec] at hclause
      have hfe : (false = true) = False := by decide
      simp only [hfe, if_false, List.nil_append, Nat.zero_add, Nat.add_zero] at hclause
      let pc := (encodeMinGirthCompactAux.encodePairGirth n g p.1 p.2
          (reachabilityVertices n p.1 p.2) auxOffset).1
      let pa := (encodeMinGirthCompactAux.encodePairGirth n g p.1 p.2
          (reachabilityVertices n p.1 p.2) auxOffset).2
      have hfold_step : ((p :: ps).foldl
          (fun (accClauses, accAux) (i, j) =>
            let trackVerts := reachabilityVertices n i j
            if trackVerts.isEmpty then (accClauses, accAux)
            else
              let (pairClauses, pairAux) := encodeMinGirthCompactAux.encodePairGirth n g i j
                  trackVerts (auxOffset + accAux)
              (accClauses ++ pairClauses, accAux + pairAux))
          ([], 0)).2 = (ps.foldl
          (fun (accClauses, accAux) (i, j) =>
            let trackVerts := reachabilityVertices n i j
            if trackVerts.isEmpty then (accClauses, accAux)
            else
              let (pairClauses, pairAux) := encodeMinGirthCompactAux.encodePairGirth n g i j
                  trackVerts (auxOffset + accAux)
              (accClauses ++ pairClauses, accAux + pairAux))
          (pc, pa)).2 := by
        simp only [pc, pa, List.foldl_cons, htrack_dec, List.nil_append, Nat.zero_add,
                   Nat.add_zero, Bool.false_eq_true, ite_false, Prod.mk.eta]
      rw [hfold_step]
      have hsplit := foldl_clause_split (g := g) auxOffset ps pc pa
      rw [hsplit] at hclause
      rcases List.mem_append.mp hclause with hcp | hrest
      · refine ⟨p.1, p.2, List.Mem.head ps, by simp [htrack_dec], auxOffset, hcp, le_refl _, ?_⟩
        exact Nat.add_le_add_left (girth_foldl_snd_ge ps pc pa auxOffset) auxOffset
      · have hshift := foldl_aux_shift (g := g) auxOffset ps pa
        rw [hshift] at hrest
        obtain ⟨m, d, hmem, hne, auxStart, hcl, hlo, hhi⟩ := ih (auxOffset + pa) hrest
        refine ⟨m, d, List.mem_cons_of_mem _ hmem, hne, auxStart, hcl, by omega, ?_⟩
        rw [girth_foldl_snd_init_cnf_indep (g := g) ps pc [] pa auxOffset,
            girth_foldl_snd_shift (g := g) ps pa auxOffset]
        omega

set_option maxHeartbeats 800000 in
/-- Aux vars in encodeMinGirthCompactAux are in [offset, offset + count) -/
lemma aux_in_encodeMinGirthCompactAux_bounds {n g : Nat} (offset : Nat)
    (c : Clause (PropVar n)) (hc : c ∈ (encodeMinGirthCompactAux n g offset).1)
    (lit : Literal (PropVar n)) (hlit : lit ∈ c)
    (idx : Nat) (hvar : Literal.var lit = .aux idx) :
    offset ≤ idx ∧ idx < offset + (encodeMinGirthCompactAux n g offset).2 := by
  unfold encodeMinGirthCompactAux at hc ⊢
  split_ifs at hc ⊢ with hg
  · simp at hc
  · simp only at hc
    obtain ⟨m, d, hmem, hne, auxStart, hcl, hlo, hhi⟩ :=
      clause_from_foldl_pair_bounds _ offset c hc
    have hmd : m < d := pairs_lt m d hmem
    have htrack_gt : ∀ k ∈ reachabilityVertices n m d, m < k := by
      intro k hk
      simp only [reachabilityVertices, List.mem_filter, List.mem_finRange, true_and,
                 Bool.and_eq_true, decide_eq_true_eq] at hk
      exact hk.1.1
    have htrack_ne : ∀ k ∈ reachabilityVertices n m d, k ≠ d := by
      intro k hk
      simp only [reachabilityVertices, List.mem_filter, List.mem_finRange, true_and,
                 Bool.and_eq_true, decide_eq_true_eq] at hk
      exact hk.2
    have hpair_bounds := aux_in_encodePairGirth_bounds m d
        (reachabilityVertices n m d) auxStart htrack_gt htrack_ne c hcl lit hlit idx hvar
    simp only at hhi ⊢
    exact ⟨by omega, by omega⟩

/-! ## Main Completeness Theorem -/

/-- Completeness for the cages encoding. -/
theorem encodeCages_complete {n k g : Nat} (σ : Assignment n)
    (hmaxdeg : ∀ v, (PropGraph.fromAssignment σ).toSimpleGraph.degree v ≤ k)
    (hmindeg : ∀ v, k ≤ (PropGraph.fromAssignment σ).toSimpleGraph.degree v)
    (hgirth : Constraint.GirthAtLeast (PropGraph.fromAssignment σ).toSimpleGraph g) :
    ∃ σ', (∀ i j h, σ' (.edge i j h) = σ (.edge i j h)) ∧
          CNF.eval σ' (encodeCages n k g) = true := by
  obtain ⟨σ_girth, hσ_girth_edge, hσ_girth_sat⟩ := encodeMinGirthCompact_complete σ hgirth

  let girthAuxEnd := girthAuxCount n g
  let maxAuxEnd := girthAuxEnd + maxDegreeAuxCount n k

  obtain ⟨σ_max, hσ_max_edge, hσ_max_sat⟩ :=
    encodeMaxDegree_fold_complete n k σ (List.finRange n) girthAuxEnd (fun v _ => hmaxdeg v)

  obtain ⟨σ_min, hσ_min_edge, hσ_min_sat⟩ :=
    encodeMinDegree_fold_complete n k σ (List.finRange n) maxAuxEnd (fun v _ => hmindeg v)

  let σ_combined := combineAux3 σ σ_girth σ_max σ_min girthAuxEnd maxAuxEnd

  refine ⟨σ_combined, ?_, ?_⟩
  · -- Edge agreement
    intro i j h; exact combineAux3_edge σ σ_girth σ_max σ_min girthAuxEnd maxAuxEnd i j h

  · -- CNF satisfaction
    show CNF.eval σ_combined (encodeCages n k g) = true
    unfold encodeCages
    simp only [CNF.eval, List.all_append, Bool.and_eq_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩

    · -- Girth CNF
      have hagree_girth : ∀ c ∈ (encodeMinGirthCompactAux n g 0).1,
          ∀ lit ∈ c, σ_combined (Literal.var lit) = σ_girth (Literal.var lit) := by
        intro c hc lit hlit
        match hv : Literal.var lit with
        | .edge i j h =>
          simp only [σ_combined, combineAux3_edge, hσ_girth_edge i j h]
        | .aux idx =>
          simp only [σ_combined]
          -- Aux vars in girth encoding are in [0, girthAuxEnd)
          have hidx_lt : idx < girthAuxEnd := by
            have ⟨_, hlt⟩ := aux_in_encodeMinGirthCompactAux_bounds 0 c hc lit hlit idx hv
            simp only [Nat.zero_add] at hlt
            exact hlt
          rw [combineAux3_aux_lt1 σ σ_girth σ_max σ_min girthAuxEnd maxAuxEnd idx hidx_lt]
      have := CNF.eval_eq_of_agree σ_combined σ_girth _ hagree_girth
      simp only [CNF.eval] at this hσ_girth_sat
      -- encodeMinGirthCompact n g = (encodeMinGirthCompactAux n g 0).1
      have heq : encodeMinGirthCompact n g = (encodeMinGirthCompactAux n g 0).1 := rfl
      rw [heq] at hσ_girth_sat
      rw [this]
      exact hσ_girth_sat

    · -- Max degree CNF (aux vars in [girthAuxEnd, maxAuxEnd))
      have hagree_max : ∀ c ∈ (encodeMaxDegree_fold n k (List.finRange n) [] girthAuxEnd).1,
          ∀ lit ∈ c, σ_combined (Literal.var lit) = σ_max (Literal.var lit) := by
        intro c hc lit hlit
        match hv : Literal.var lit with
        | .edge i j h =>
          simp only [σ_combined, combineAux3_edge, hσ_max_edge]
        | .aux idx =>
          simp only [σ_combined]
          have ⟨hidx_ge, hidx_lt⟩ := aux_in_encodeMaxDegree_fold_bounds
            (List.finRange n) girthAuxEnd c hc lit hlit idx hv
          have hidx_lt' : idx < maxAuxEnd := by
            unfold maxAuxEnd maxDegreeAuxCount
            rw [encodeMaxDegree_fold_snd_offset n k (List.finRange n) girthAuxEnd] at hidx_lt
            exact hidx_lt
          rw [combineAux3_aux_mid σ σ_girth σ_max σ_min girthAuxEnd maxAuxEnd idx hidx_ge hidx_lt']
      have := CNF.eval_eq_of_agree σ_combined σ_max _ hagree_max
      simp only [CNF.eval] at this hσ_max_sat
      rw [this]; exact hσ_max_sat

    · -- Min degree CNF (aux vars in [maxAuxEnd, ...))
      have hagree_min : ∀ c ∈ (encodeMinDegree_fold n k (List.finRange n) [] maxAuxEnd).1,
          ∀ lit ∈ c, σ_combined (Literal.var lit) = σ_min (Literal.var lit) := by
        intro c hc lit hlit
        match hv : Literal.var lit with
        | .edge i j h =>
          simp only [σ_combined, combineAux3_edge, hσ_min_edge]
        | .aux idx =>
          simp only [σ_combined]
          have hidx_ge : idx ≥ maxAuxEnd :=
            aux_in_encodeMinDegree_fold' (List.finRange n) maxAuxEnd c hc lit hlit idx hv
          have h12 : girthAuxEnd ≤ maxAuxEnd := Nat.le_add_right girthAuxEnd (maxDegreeAuxCount n k)
          rw [combineAux3_aux_ge2 σ σ_girth σ_max σ_min girthAuxEnd maxAuxEnd idx h12 hidx_ge]
      have := CNF.eval_eq_of_agree σ_combined σ_min _ hagree_min
      simp only [CNF.eval] at this hσ_min_sat
      rw [this]; exact hσ_min_sat

end LeanSMS.Encode
