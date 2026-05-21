/-
  LeanSMS - Degree Constraint Correctness Proofs
  Soundness and completeness for degree encoding
-/

import LeanSMS.Encode.DegreeConstraints
import LeanSMS.Encode.SequentialCounterProof

namespace LeanSMS.Encode

open LeanSMS

-- PropVar n is decidable since its components are
instance : DecidableEq (PropVar n) := fun v w =>
  match v, w with
  | .edge i₁ j₁ h₁, .edge i₂ j₂ h₂ =>
    if hi : i₁ = i₂ then
      if hj : j₁ = j₂ then
        isTrue (by subst hi hj; rfl)
      else
        isFalse (by intro heq; cases heq; exact hj rfl)
    else
      isFalse (by intro heq; cases heq; exact hi rfl)
  | .edge _ _ _, .aux _ => isFalse (by intro heq; cases heq)
  | .aux _, .edge _ _ _ => isFalse (by intro heq; cases heq)
  | .aux idx₁, .aux idx₂ =>
    if h : idx₁ = idx₂ then
      isTrue (by subst h; rfl)
    else
      isFalse (by intro heq; cases heq; exact h rfl)


/-! ### Helper Lemmas -/

/-- The edge function of PropGraph.fromAssignment is given by the dite expression -/
lemma fromAssignment_edge_dite (n : Nat) (v w : Fin n) (σ : Assignment n) :
    (PropGraph.fromAssignment σ).edge v w =
    (if h : v.val < w.val then σ (.edge v w h)
     else if h' : w.val < v.val then σ (.edge w v h')
     else false) := rfl

/-- The filterMap operation for vertexEdgeVars applied to a single element (with id ∘ σ) -/
lemma vertexEdgeVar_option_eq (n : Nat) (v w : Fin n) (σ : Assignment n) :
    (Option.map (id ∘ σ) (if h : v.val < w.val then some (PropVar.edge v w h)
                   else if h' : w.val < v.val then some (PropVar.edge w v h')
                   else none)).getD false = (PropGraph.fromAssignment σ).edge v w := by
  rw [fromAssignment_edge_dite]
  split_ifs with hvw hwv
  · simp only [Function.comp_apply, id_eq, Option.map_some, Option.getD_some]
  · simp only [Function.comp_apply, id_eq, Option.map_some, Option.getD_some]
  · simp only [Option.map_none, Option.getD_none]

/-- For nodup lists, countP equals the card of the filtered toFinset -/
lemma countP_finRange_eq_card_filter (n : Nat) (p : Fin n → Bool) :
    (List.finRange n).countP p = (Finset.univ.filter fun x => p x).card := by
  rw [List.countP_eq_length_filter]
  have hnodup : (List.finRange n).Nodup := List.nodup_finRange n
  have hnodup' : (List.filter p (List.finRange n)).Nodup := hnodup.filter p
  rw [← List.toFinset_card_of_nodup hnodup']
  rw [List.toFinset_filter]
  rw [List.toFinset_finRange]

/-- The filter of edge predicate equals neighborFinset -/
lemma filter_edge_eq_neighborFinset (n : Nat) (v : Fin n) (pg : PropGraph n) :
    (Finset.univ.filter fun w => pg.edge v w) = pg.toSimpleGraph.neighborFinset v := by
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
  constructor <;> intro h <;> exact h

/-- The edge variables for vertex v, when evaluated, count the degree of v -/
theorem vertexEdgeVars_count_eq_degree (n : Nat) (v : Fin n) (σ : Assignment n) :
    ((vertexEdgeVars n v).map σ).countP id =
    (PropGraph.fromAssignment σ).toSimpleGraph.degree v := by
  -- Step 1: Use countP_map to simplify
  rw [List.countP_map]
  -- Step 2: Unfold vertexEdgeVars and use countP_filterMap
  unfold vertexEdgeVars
  rw [List.countP_filterMap]
  -- Step 3: Show the predicate equals the edge function using funext
  have h_pred : (fun a => (Option.map (id ∘ σ)
        (if hlt : v.val < a.val then some (PropVar.edge v a hlt)
         else if hgt : a.val < v.val then some (PropVar.edge a v hgt) else none)).getD false) =
       (fun w => (PropGraph.fromAssignment σ).edge v w) := by
    funext w
    exact vertexEdgeVar_option_eq n v w σ
  rw [h_pred]
  -- Step 4: Use countP_finRange_eq_card_filter
  rw [countP_finRange_eq_card_filter]
  -- Step 5: Use filter_edge_eq_neighborFinset
  rw [filter_edge_eq_neighborFinset]
  -- Step 6: Use card_neighborFinset_eq_degree
  exact SimpleGraph.card_neighborFinset_eq_degree _ _

/-! ## Maximum Degree Soundness

If the max degree encoding is satisfied, then all vertices have degree ≤ d.
-/

/-- Soundness for single vertex: CNF satisfied implies degree ≤ d -/
theorem encodeMaxDegreeVertex_sound (n : Nat) (v : Fin n) (d : Nat)
    (σ : Assignment n) (auxOffset : Nat)
    (hsat : CNF.eval σ (encodeMaxDegreeVertex n v d auxOffset).1 = true) :
    (PropGraph.fromAssignment σ).toSimpleGraph.degree v ≤ d := by
  -- encodeMaxDegreeVertex unfolds to encodeAtMostK applied to vertex edge vars
  unfold encodeMaxDegreeVertex at hsat
  -- By sequential counter soundness, the count is ≤ d
  have hcount := encodeAtMostK_sound σ (vertexEdgeVars n v) d auxOffset hsat
  -- By bridge lemma, count equals degree
  rw [vertexEdgeVars_count_eq_degree] at hcount
  exact hcount

/-! ### CNF Evaluation Helpers -/

/-- If l1 ⊆ l2 and all elements of l2 satisfy p, then all elements of l1 satisfy p -/
lemma List.all_subset {α : Type*} {p : α → Bool} {l1 l2 : List α}
    (h : l1 ⊆ l2) (hall : l2.all p = true) : l1.all p = true := by
  induction l1 with
  | nil => simp
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true]
    constructor
    · have hx : x ∈ l2 := h List.mem_cons_self
      exact List.all_eq_true.mp hall x hx
    · exact ih (List.subset_of_cons_subset h)

/-- If f1 ⊆ f2 as lists and f2 is satisfied, then f1 is satisfied -/
lemma CNF.eval_subset {α : Type*} {σ : α → Bool} {f1 f2 : CNF α}
    (h : f1 ⊆ f2) (hsat : CNF.eval σ f2 = true) : CNF.eval σ f1 = true := by
  unfold CNF.eval at *
  exact List.all_subset h hsat

/-! ### Structural Lemmas for foldl with append -/

/-- The foldl for encodeMaxDegree produces a CNF and offset -/
def encodeMaxDegree_fold (n d : Nat) (vs : List (Fin n)) (init : CNF (PropVar n)) (initOffset : Nat) :
    CNF (PropVar n) × Nat :=
  vs.foldl (fun (acc, offset) v =>
    let (cnf, used) := encodeMaxDegreeVertex n v d offset
    (acc ++ cnf, offset + used)) (init, initOffset)

/-- Unfolding encodeMaxDegree_fold for nil case -/
@[simp] lemma encodeMaxDegree_fold_nil (n d : Nat) (init : CNF (PropVar n)) (initOffset : Nat) :
    encodeMaxDegree_fold n d [] init initOffset = (init, initOffset) := rfl

/-- Unfolding encodeMaxDegree_fold for cons case -/
lemma encodeMaxDegree_fold_cons' (n d : Nat) (v : Fin n) (vs : List (Fin n))
    (init : CNF (PropVar n)) (initOffset : Nat) :
    encodeMaxDegree_fold n d (v :: vs) init initOffset =
    encodeMaxDegree_fold n d vs (init ++ (encodeMaxDegreeVertex n v d initOffset).1)
                                (initOffset + (encodeMaxDegreeVertex n v d initOffset).2) := rfl

/-- The first component of encodeMaxDegree_fold is the concatenation of init with all vertex CNFs -/
lemma encodeMaxDegree_fold_result (n d : Nat) (vs : List (Fin n)) (init : CNF (PropVar n)) (initOffset : Nat) :
    (encodeMaxDegree_fold n d vs init initOffset).1 =
    init ++ (encodeMaxDegree_fold n d vs [] initOffset).1 := by
  induction vs generalizing init initOffset with
  | nil => simp
  | cons v vs ih =>
    rw [encodeMaxDegree_fold_cons', encodeMaxDegree_fold_cons']
    simp only [List.nil_append]
    let cnf_v := (encodeMaxDegreeVertex n v d initOffset).1
    let newOffset := initOffset + (encodeMaxDegreeVertex n v d initOffset).2
    rw [ih (init := init ++ cnf_v) (initOffset := newOffset)]
    rw [ih (init := cnf_v) (initOffset := newOffset)]
    simp only [List.append_assoc]

/-- For a cons list, the result includes the first vertex's CNF -/
lemma encodeMaxDegree_fold_cons (n d : Nat) (v : Fin n) (vs : List (Fin n)) (initOffset : Nat) :
    (encodeMaxDegree_fold n d (v :: vs) [] initOffset).1 =
    (encodeMaxDegreeVertex n v d initOffset).1 ++
    (encodeMaxDegree_fold n d vs [] (initOffset + (encodeMaxDegreeVertex n v d initOffset).2)).1 := by
  rw [encodeMaxDegree_fold_cons']
  rw [encodeMaxDegree_fold_result]
  simp only [List.nil_append]

/-- Key lemma: for any v in the list, its CNF is a subset of the fold result -/
lemma encodeMaxDegree_fold_vertex_subset (n d : Nat) (vs : List (Fin n)) (initOffset : Nat)
    (v : Fin n) (hv : v ∈ vs) :
    ∃ offset, (encodeMaxDegreeVertex n v d offset).1 ⊆ (encodeMaxDegree_fold n d vs [] initOffset).1 := by
  induction vs generalizing initOffset with
  | nil => simp at hv
  | cons w ws ih =>
    cases List.mem_cons.mp hv with
    | inl heq =>
      -- v = w, so the CNF for v is the first part of the fold result
      subst heq
      use initOffset
      rw [encodeMaxDegree_fold_cons]
      exact List.subset_append_left _ _
    | inr hmem =>
      -- v ∈ ws, use induction hypothesis
      let newOffset := initOffset + (encodeMaxDegreeVertex n w d initOffset).2
      obtain ⟨offset, hsub⟩ := ih newOffset hmem
      use offset
      rw [encodeMaxDegree_fold_cons]
      exact List.subset_append_of_subset_right _ hsub

/-- encodeMaxDegree equals the fold result -/
lemma encodeMaxDegree_eq_fold (n d : Nat) :
    encodeMaxDegree n d = (encodeMaxDegree_fold n d (List.finRange n) [] 0).1 := by
  unfold encodeMaxDegree encodeMaxDegree_fold
  rfl

/-- For any vertex v, its CNF is contained in encodeMaxDegree -/
lemma encodeMaxDegree_vertex_subset (n d : Nat) (v : Fin n) :
    ∃ offset, (encodeMaxDegreeVertex n v d offset).1 ⊆ encodeMaxDegree n d := by
  rw [encodeMaxDegree_eq_fold]
  exact encodeMaxDegree_fold_vertex_subset n d (List.finRange n) 0 v (List.mem_finRange v)

/-- Soundness for all vertices: CNF satisfied implies max degree ≤ d -/
theorem encodeMaxDegree_sound (n : Nat) (d : Nat) (σ : Assignment n)
    (hsat : CNF.eval σ (encodeMaxDegree n d) = true) :
    ∀ v, (PropGraph.fromAssignment σ).toSimpleGraph.degree v ≤ d := by
  intro v
  -- Get the offset where vertex v's CNF is contained in the full encoding
  obtain ⟨offset, hsub⟩ := encodeMaxDegree_vertex_subset n d v
  -- Since the whole CNF is satisfied and vertex v's CNF is a subset, v's CNF is satisfied
  have hsat_v : CNF.eval σ (encodeMaxDegreeVertex n v d offset).1 = true :=
    CNF.eval_subset hsub hsat
  exact encodeMaxDegreeVertex_sound n v d σ offset hsat_v

/-! ## Maximum Degree Completeness

If all vertices have degree ≤ d, then the CNF is satisfiable.
-/

/-- All variables in vertexEdgeVars are edge variables -/
lemma vertexEdgeVars_all_edge (n : Nat) (v : Fin n) :
    ∀ x ∈ vertexEdgeVars n v, ∃ i j h, x = PropVar.edge i j h := by
  intro x hx
  unfold vertexEdgeVars at hx
  simp only [List.mem_filterMap] at hx
  obtain ⟨w, _, hx_eq⟩ := hx
  split_ifs at hx_eq with hvw hwv
  · simp only [Option.some.injEq] at hx_eq
    exact ⟨v, w, hvw, hx_eq.symm⟩
  · simp only [Option.some.injEq] at hx_eq
    exact ⟨w, v, hwv, hx_eq.symm⟩

/-! ### Combined Assignment for Completeness Proofs -/

/-- An assignment that uses σ on all edges and σ' on aux variables.
    This is the key construction for completeness: we take the aux variable
    values from an existential witness but preserve all edge values from σ. -/
def combineEdgeAux (σ σ' : Assignment n) : Assignment n := fun v =>
  match v with
  | .edge i j h => σ (.edge i j h)
  | .aux idx => σ' (.aux idx)

/-- combineEdgeAux preserves all edge values from σ -/
lemma combineEdgeAux_edge (σ σ' : Assignment n) (i j : Fin n) (h : i < j) :
    combineEdgeAux σ σ' (.edge i j h) = σ (.edge i j h) := rfl

/-- combineEdgeAux uses σ' for aux variables -/
lemma combineEdgeAux_aux (σ σ' : Assignment n) (idx : Nat) :
    combineEdgeAux σ σ' (.aux idx) = σ' (.aux idx) := rfl

/-- Literal evaluation depends only on the assigned value -/
lemma Literal.eval_eq_of_var_eq {α : Type*} (σ₁ σ₂ : α → Bool) (lit : Literal α)
    (h : σ₁ (Literal.var lit) = σ₂ (Literal.var lit)) :
    Literal.eval σ₁ lit = Literal.eval σ₂ lit := by
  simp only [Literal.eval, Literal.var] at *
  rw [h]

/-- Clause evaluation depends only on values of variables appearing in the clause -/
lemma Clause.eval_eq_of_agree {α : Type*} (σ₁ σ₂ : α → Bool) (c : Clause α)
    (h : ∀ lit ∈ c, σ₁ (Literal.var lit) = σ₂ (Literal.var lit)) :
    Clause.eval σ₁ c = Clause.eval σ₂ c := by
  simp only [Clause.eval]
  induction c with
  | nil => rfl
  | cons lit lits ih =>
    simp only [List.any_cons]
    have h1 : Literal.eval σ₁ lit = Literal.eval σ₂ lit :=
      Literal.eval_eq_of_var_eq σ₁ σ₂ lit (h lit List.mem_cons_self)
    have h2 : lits.any (Literal.eval σ₁) = lits.any (Literal.eval σ₂) :=
      ih (fun l hl => h l (List.mem_cons_of_mem _ hl))
    rw [h1, h2]

/-- CNF evaluation depends only on values of variables appearing in the CNF -/
lemma CNF.eval_eq_of_agree {α : Type*} (σ₁ σ₂ : α → Bool) (f : CNF α)
    (h : ∀ c ∈ f, ∀ lit ∈ c, σ₁ (Literal.var lit) = σ₂ (Literal.var lit)) :
    CNF.eval σ₁ f = CNF.eval σ₂ f := by
  simp only [CNF.eval]
  induction f with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.all_cons]
    have h1 : Clause.eval σ₁ c = Clause.eval σ₂ c :=
      Clause.eval_eq_of_agree σ₁ σ₂ c (h c List.mem_cons_self)
    have h2 : cs.all (Clause.eval σ₁) = cs.all (Clause.eval σ₂) :=
      ih (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))
    rw [h1, h2]

/-! ### Edge Variables in Sequential Counter CNF -/

/-- Edge variables in encodeAtMostK CNF come from the input vars list.
    This is a structural property: the sequential counter only uses edge vars from `vars`. -/
lemma edge_in_encodeAtMostK {n : Nat} (vars : List (PropVar n)) (k auxOffset : Nat)
    (c : Clause (PropVar n)) (hc : c ∈ (encodeAtMostK n vars k auxOffset).1)
    (lit : Literal (PropVar n)) (hlit : lit ∈ c)
    (i j : Fin n) (h : i < j) (hvar : Literal.var lit = .edge i j h) :
    PropVar.edge i j h ∈ vars := by
  unfold encodeAtMostK at hc
  by_cases hk0 : k = 0
  · -- k = 0: CNF is vars.map fun v => [Literal.neg v]
    simp only [hk0, ↓reduceIte] at hc
    simp only [List.mem_map] at hc
    obtain ⟨v, hv_mem, hc_eq⟩ := hc
    subst hc_eq
    simp only [List.mem_singleton] at hlit
    subst hlit
    simp only [Literal.var, Literal.neg] at hvar
    rw [← hvar]; exact hv_mem
  · by_cases hlen : vars.length ≤ k
    · -- vars.length ≤ k: empty CNF
      simp only [hk0, hlen, ↓reduceIte, List.not_mem_nil] at hc
    · -- vars.length > k, so vars.length > 0
      have hlen0 : vars.length ≠ 0 := by omega
      simp only [hk0, hlen, hlen0, ↓reduceIte] at hc
      unfold seqCounterClauses seqCounterClausesAux at hc
      simp only [List.mem_append] at hc
      -- Array size facts
      have hsize : vars.toArray.size > 0 := by simp; omega
      have hsize_eq : vars.toArray.size = vars.length := by simp
      have hmem_transfer : ∀ idx (hidx : idx < vars.toArray.size), vars.toArray[idx]'hidx ∈ vars := by
        intro idx hidx
        have hmem : vars.toArray[idx]'hidx ∈ vars.toArray := Array.getElem_mem hidx
        rw [← List.mem_toArray]
        exact hmem
      -- Helper: getCounterVarAux returns aux or vars[0] (at row=0, col=0)
      have hcv_aux_or_vars0 : ∀ row col,
          (∃ idx, getCounterVarAux n vars.toArray k auxOffset row col = PropVar.aux idx) ∨
          (row = 0 ∧ col = 0 ∧ getCounterVarAux n vars.toArray k auxOffset row col = vars.toArray[0]!) := by
        intro row col
        unfold getCounterVarAux
        split_ifs with hrow hcol
        · right; exact ⟨hrow, hcol, rfl⟩
        · left; exact ⟨_, rfl⟩
        · left; exact ⟨_, rfl⟩
      -- Case split: base or overflow clauses
      rcases hc with hbase | hoverflow
      · -- c ∈ seqCounterBaseClauses
        unfold seqCounterBaseClauses at hbase
        simp only [List.size_toArray, hlen0, false_or, hk0, ↓reduceIte, List.mem_append] at hbase
        rcases hbase with hinit | htransfer
        · -- initClauses: only aux vars
          simp only [List.mem_map] at hinit
          obtain ⟨jval, _, hc_eq⟩ := hinit
          subst hc_eq
          simp only [List.mem_singleton] at hlit
          subst hlit
          simp only [Literal.var, Literal.neg] at hvar
          -- This is PropVar.aux, contradiction with edge
          cases hvar
        · -- transferClauses: flatMap over indices
          simp only [List.mem_flatMap] at htransfer
          obtain ⟨idx, hidx_range, hc_in_idx⟩ := htransfer
          simp only [List.mem_range] at hidx_range
          -- c is in the clauses for index idx
          simp only [List.mem_append, List.mem_singleton] at hc_in_idx
          rcases hc_in_idx with hc1 | hjclauses
          · -- c1: [Literal.neg xi1, Literal.pos (getCV (idx+1) 0)]
            subst hc1
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hlit
            rcases hlit with hlit_neg | hlit_pos
            · -- Literal.neg (vars.toArray[idx+1]!)
              subst hlit_neg
              simp only [Literal.var, Literal.neg] at hvar
              -- vars.toArray[idx+1]! is in vars
              have hidx1 : idx + 1 < vars.toArray.size := by simp; omega
              rw [← hvar]
              rw [getElem!_pos vars.toArray (idx + 1) hidx1]
              exact hmem_transfer (idx + 1) hidx1
            · -- Literal.pos (getCV (idx+1) 0) - this is aux since row > 0
              subst hlit_pos
              simp only [Literal.var, Literal.pos] at hvar
              rcases hcv_aux_or_vars0 (idx + 1) 0 with ⟨aidx, haux⟩ | ⟨hrow0, _, _⟩
              · rw [haux] at hvar; cases hvar
              · omega  -- idx + 1 ≠ 0
          · simp only [List.mem_flatMap] at hjclauses
            obtain ⟨jval, hjval_range, hc_in_j⟩ := hjclauses
            simp only [List.mem_range] at hjval_range
            simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hc_in_j
            let getCV := getCounterVarAux n vars.toArray k auxOffset
            let xi1 := vars.toArray[idx + 1]!
            let prevCV := getCV idx jval
            let currCV := getCV (idx + 1) jval
            have hcv_edge_vars0 : ∀ row col, (∃ i' j' h', getCV row col = .edge i' j' h') →
                getCV row col ∈ vars := by
              intro row col ⟨i', j', h', heq⟩
              simp only [getCV] at heq ⊢
              rcases hcv_aux_or_vars0 row col with ⟨aidx, haux⟩ | ⟨hrow0, hcol0, hvars0⟩
              · rw [haux] at heq; cases heq
              · rw [hvars0]
                have h0 : 0 < vars.toArray.size := hsize
                rw [getElem!_pos vars.toArray 0 h0]
                exact hmem_transfer 0 h0
            have hidx1 : idx + 1 < vars.toArray.size := by simp; omega
            have hxi1_mem : xi1 ∈ vars := by
              simp only [xi1, getElem!_pos vars.toArray (idx + 1) hidx1]
              exact hmem_transfer (idx + 1) hidx1
            have hcv_edge_mem : ∀ r c, getCV r c = PropVar.edge i j h → PropVar.edge i j h ∈ vars := by
              intro r c heq
              have hmem := hcv_edge_vars0 r c ⟨i, j, h, heq⟩
              rw [heq] at hmem; exact hmem
            -- Helper: if xi1 is an edge, it's in vars
            have hxi1_edge_mem : xi1 = PropVar.edge i j h → PropVar.edge i j h ∈ vars := by
              intro heq; rw [← heq]; exact hxi1_mem
            have close_goal : ∀ x, lit = Literal.pos x ∨ lit = Literal.neg x →
                (x = xi1 ∨ ∃ r c, x = getCV r c) → PropVar.edge i j h ∈ vars := by
              intro x hliteq hxkind
              rcases hliteq with heq | heq <;>
                (subst heq; simp only [Literal.var, Literal.pos, Literal.neg] at hvar)
              all_goals rcases hxkind with hxi | ⟨r, c, hrc⟩
              all_goals (first | (subst hxi; exact hxi1_edge_mem hvar)
                               | (subst hrc; exact hcv_edge_mem _ _ hvar))
            by_cases hjlt : jval < k - 1
            · -- jval < k - 1: incClauses = [c4, c5]
              simp only [hjlt, ↓reduceIte, List.mem_cons, List.mem_nil_iff, or_false] at hc_in_j
              -- c is one of: c2, c3, c4, c5
              rcases hc_in_j with (hceq | hceq) | (hceq | hceq) <;>
                (subst hceq; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hlit)
              -- c2: [neg prevCV, pos currCV]
              · rcases hlit with h | h
                · exact close_goal _ (Or.inr h) (Or.inr ⟨_, _, rfl⟩)
                · exact close_goal _ (Or.inl h) (Or.inr ⟨_, _, rfl⟩)
              -- c3: [pos prevCV, pos xi1, neg currCV]
              · rcases hlit with h | h | h
                · exact close_goal _ (Or.inl h) (Or.inr ⟨_, _, rfl⟩)
                · exact close_goal _ (Or.inl h) (Or.inl rfl)
                · exact close_goal _ (Or.inr h) (Or.inr ⟨_, _, rfl⟩)
              -- c4: [neg prevCV, neg xi1, pos (getCV (idx+1) (jval+1))]
              · rcases hlit with h | h | h
                · exact close_goal _ (Or.inr h) (Or.inr ⟨_, _, rfl⟩)
                · exact close_goal _ (Or.inr h) (Or.inl rfl)
                · exact close_goal _ (Or.inl h) (Or.inr ⟨_, _, rfl⟩)
              -- c5: [pos prevCV, neg (getCV (idx+1) (jval+1))]
              · rcases hlit with h | h
                · exact close_goal _ (Or.inl h) (Or.inr ⟨_, _, rfl⟩)
                · exact close_goal _ (Or.inr h) (Or.inr ⟨_, _, rfl⟩)
            · -- jval ≥ k - 1: incClauses = []
              simp only [hjlt, ↓reduceIte, List.not_mem_nil, or_false] at hc_in_j
              -- c is one of: c2, c3
              rcases hc_in_j with hceq | hceq <;>
                (subst hceq; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hlit)
              -- c2: [neg prevCV, pos currCV]
              · rcases hlit with h | h
                · exact close_goal _ (Or.inr h) (Or.inr ⟨_, _, rfl⟩)
                · exact close_goal _ (Or.inl h) (Or.inr ⟨_, _, rfl⟩)
              -- c3: [pos prevCV, pos xi1, neg currCV]
              · rcases hlit with h | h | h
                · exact close_goal _ (Or.inl h) (Or.inr ⟨_, _, rfl⟩)
                · exact close_goal _ (Or.inl h) (Or.inl rfl)
                · exact close_goal _ (Or.inr h) (Or.inr ⟨_, _, rfl⟩)
      · -- c ∈ seqCounterOverflowClauses
        unfold seqCounterOverflowClauses at hoverflow
        simp only [List.size_toArray, hlen0, false_or, hk0, ↓reduceIte, List.mem_map] at hoverflow
        obtain ⟨idx, hidx_range, hc_eq⟩ := hoverflow
        simp only [List.mem_range] at hidx_range
        subst hc_eq
        -- c = [Literal.neg (getCV idx (k-1)), Literal.neg (vars.toArray[idx+1]!)]
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hlit
        rcases hlit with hlit1 | hlit2
        · -- Literal.neg (getCV idx (k-1))
          subst hlit1
          simp only [Literal.var, Literal.neg] at hvar
          -- k ≠ 0 so k - 1 could be 0 only if k = 1
          rcases hcv_aux_or_vars0 idx (k - 1) with ⟨aidx, haux⟩ | ⟨hrow0, hcol0, heq⟩
          · rw [haux] at hvar; cases hvar
          · -- idx = 0, k - 1 = 0, so k = 1
            rw [heq] at hvar
            have h0 : 0 < vars.toArray.size := hsize
            rw [getElem!_pos vars.toArray 0 h0] at hvar
            rw [← hvar]
            exact hmem_transfer 0 h0
        · -- Literal.neg (vars.toArray[idx+1]!)
          subst hlit2
          simp only [Literal.var, Literal.neg] at hvar
          have hidx1 : idx + 1 < vars.toArray.size := by simp; omega
          rw [← hvar]
          rw [getElem!_pos vars.toArray (idx + 1) hidx1]
          exact hmem_transfer (idx + 1) hidx1

/-- Helper: getCounterVarAux returns aux idx in bounds when it returns an aux var -/
lemma getCounterVarAux_aux_bounds {n : Nat} (vars : Array (PropVar n)) (k auxOffset row col : Nat)
    (hk : k > 0) (hvars : vars.size > 0) (hrow : row < vars.size) (hcol : col < k)
    (hvars_edge : ∀ i (hi : i < vars.size), ∃ a b hab, vars[i] = PropVar.edge a b hab)
    (idx : Nat) (haux : getCounterVarAux n vars k auxOffset row col = .aux idx) :
    auxOffset ≤ idx ∧ idx < auxOffset + (k - 1) + (vars.size - 1) * k := by
  unfold getCounterVarAux at haux
  split_ifs at haux with hrow0 hcol0
  · -- row = 0, col = 0: returns vars[0]!, not aux - contradiction
    exfalso
    simp only [getElem!_pos vars 0 hvars] at haux
    obtain ⟨a, b, hab, heq⟩ := hvars_edge 0 hvars
    rw [heq] at haux
    cases haux
  · -- row = 0, col > 0: returns aux (auxOffset + col - 1)
    have hcol_pos : col > 0 := Nat.pos_iff_ne_zero.mpr hcol0
    simp only [PropVar.aux.injEq] at haux
    constructor
    · omega
    · omega
  · -- row > 0: returns aux (auxOffset + (k - 1) + (row - 1) * k + col)
    simp only [PropVar.aux.injEq] at haux
    have hrow_pos : row > 0 := Nat.pos_iff_ne_zero.mpr hrow0
    constructor
    · omega
    · -- idx = auxOffset + (k - 1) + (row - 1) * k + col
      -- Need: idx < auxOffset + (k - 1) + (vars.size - 1) * k
      subst haux
      -- (row - 1) * k + col < (vars.size - 1) * k because row < vars.size and col < k
      have hkey : (row - 1) * k + col < (vars.size - 1) * k := by
        have h2 : row ≤ vars.size - 1 := by omega
        have h3 : row * k ≤ (vars.size - 1) * k := Nat.mul_le_mul_right k h2
        have h4 : (row - 1) * k + k = row * k := by
          have : row - 1 + 1 = row := Nat.sub_add_cancel hrow_pos
          calc (row - 1) * k + k = (row - 1 + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
            _ = row * k := by rw [this]
        calc (row - 1) * k + col < (row - 1) * k + k := by omega
          _ = row * k := h4
          _ ≤ (vars.size - 1) * k := h3
      omega

/-- Aux variables in encodeAtMostK CNF are in range [auxOffset, auxOffset + used).
    This bounds the aux vars used by the sequential counter encoding.
    Requires that vars only contains edge vars (true for vertexEdgeVars). -/
lemma aux_in_encodeAtMostK {n : Nat} (vars : List (PropVar n)) (k auxOffset : Nat)
    (hvars_edge : ∀ v ∈ vars, ∃ i j h, v = PropVar.edge i j h)
    (c : Clause (PropVar n)) (hc : c ∈ (encodeAtMostK n vars k auxOffset).1)
    (lit : Literal (PropVar n)) (hlit : lit ∈ c)
    (idx : Nat) (hvar : Literal.var lit = .aux idx) :
    auxOffset ≤ idx ∧ idx < auxOffset + (encodeAtMostK n vars k auxOffset).2 := by
  unfold encodeAtMostK at hc ⊢
  by_cases hk0 : k = 0
  · -- k = 0: all literals are Literal.neg v for edge vars v
    simp only [hk0, ↓reduceIte] at hc
    simp only [List.mem_map] at hc
    obtain ⟨v, hv_mem, hc_eq⟩ := hc
    subst hc_eq
    simp only [List.mem_singleton] at hlit
    subst hlit
    simp only [Literal.var, Literal.neg] at hvar
    obtain ⟨i, j, h, hv_eq⟩ := hvars_edge v hv_mem
    rw [hv_eq] at hvar
    cases hvar
  · by_cases hlen : vars.length ≤ k
    · -- vars.length ≤ k: empty CNF, contradiction
      simp only [hk0, hlen, ↓reduceIte] at hc
      cases hc
    · have hlen0 : vars.length ≠ 0 := by omega
      -- Main case: seqCounterClauses
      simp only [hk0, hlen, hlen0, ↓reduceIte] at hc ⊢
      -- Unfold to base + overflow clauses
      unfold seqCounterClauses seqCounterClausesAux at hc
      simp only [List.mem_append] at hc
      have hk_pos : k > 0 := Nat.pos_iff_ne_zero.mpr hk0
      have hsize : vars.toArray.size > 0 := by simp; omega
      have hsize_eq : vars.toArray.size = vars.length := by simp
      -- Helper for aux bounds
      let getCV := getCounterVarAux n vars.toArray k auxOffset
      have hvars_arr_edge : ∀ i (hi : i < vars.toArray.size), ∃ a b hab, vars.toArray[i] = PropVar.edge a b hab := by
        intro i hi
        have hi' : i < vars.length := by simp at hi; exact hi
        have heq : vars.toArray[i] = vars[i] := by simp [List.getElem_toArray]
        rw [heq]
        have hmem : vars[i] ∈ vars := List.getElem_mem hi'
        exact hvars_edge _ hmem
      have haux_bounds : ∀ row col (hrow : row < vars.toArray.size) (hcol : col < k) idx',
          getCV row col = .aux idx' →
          auxOffset ≤ idx' ∧ idx' < auxOffset + ((k - 1) + (vars.length - 1) * k) := by
        intro row col hrow hcol idx' haux
        rw [← hsize_eq]
        have h := getCounterVarAux_aux_bounds vars.toArray k auxOffset row col hk_pos hsize hrow hcol hvars_arr_edge idx' haux
        constructor
        · exact h.1
        · have : auxOffset + (k - 1) + (vars.toArray.size - 1) * k =
                 auxOffset + ((k - 1) + (vars.toArray.size - 1) * k) := by omega
          omega
      rcases hc with hbase | hoverflow
      · -- Base clauses
        unfold seqCounterBaseClauses at hbase
        have hsize_ne0 : vars.toArray.size ≠ 0 := Nat.pos_iff_ne_zero.mp hsize
        simp only [hsize_ne0, hk0, or_false, ↓reduceIte, List.mem_append] at hbase
        rcases hbase with hinit | htransfer
        · -- initClauses: [Literal.neg (row0ColAux (j + 1))] for j in 0..k-2
          simp only [List.mem_map] at hinit
          obtain ⟨j, hj_range, hc_eq⟩ := hinit
          simp only [List.mem_range] at hj_range
          subst hc_eq
          simp only [List.mem_singleton] at hlit
          subst hlit
          simp only [Literal.var, Literal.neg] at hvar
          cases hvar
          constructor <;> omega
        · -- transferClauses
          simp only [List.mem_flatMap] at htransfer
          obtain ⟨i, hi_range, hc_in_i⟩ := htransfer
          simp only [List.mem_range] at hi_range
          simp only [List.mem_append, List.mem_singleton] at hc_in_i
          rcases hc_in_i with hc1 | hjclauses
          · -- c1: [Literal.neg xi1, Literal.pos (getCV (i + 1) 0)]
            subst hc1
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hlit
            rcases hlit with hlit_neg | hlit_pos
            · -- Literal.neg xi1: edge var, contradiction
              subst hlit_neg
              simp only [Literal.var, Literal.neg] at hvar
              have hi1 : i + 1 < vars.toArray.size := by simp; omega
              rw [getElem!_pos vars.toArray (i + 1) hi1] at hvar
              have hi1' : i + 1 < vars.length := by simp at hi1; exact hi1
              have heq : vars.toArray[i + 1] = vars[i + 1] := by simp [List.getElem_toArray]
              rw [heq] at hvar
              have hmem : vars[i + 1] ∈ vars := List.getElem_mem hi1'
              obtain ⟨a, b, hab, heq'⟩ := hvars_edge _ hmem
              rw [heq'] at hvar
              cases hvar
            · -- Literal.pos (getCV (i + 1) 0): check if aux or vars[0]
              subst hlit_pos
              simp only [Literal.var, Literal.pos] at hvar
              have hi1 : i + 1 < vars.toArray.size := by simp; omega
              exact haux_bounds (i + 1) 0 hi1 hk_pos idx hvar
          · -- jClauses
            simp only [List.mem_flatMap] at hjclauses
            obtain ⟨j, hj_range, hc_in_j⟩ := hjclauses
            simp only [List.mem_range] at hj_range
            simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hc_in_j
            -- Helper bounds
            have hi_bound : i < vars.toArray.size := by simp; omega
            have hi1_bound : i + 1 < vars.toArray.size := by simp; omega
            have hj_bound : j < k := hj_range
            rcases hc_in_j with ⟨hc2 | hc3⟩ | hincr
            · -- c2: [Literal.neg prevCV, Literal.pos currCV]
              subst hc2
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hlit
              rcases hlit with hlit1 | hlit2
              · subst hlit1
                simp only [Literal.var, Literal.neg] at hvar
                -- getCV i j could be aux or vars[0] (if i=0, j=0)
                by_cases hi0 : i = 0
                · by_cases hj0 : j = 0
                  · -- i = 0, j = 0: getCV 0 0 = vars[0]!, not aux
                    simp only [hi0, hj0, getCounterVarAux, ↓reduceIte] at hvar
                    rw [getElem!_pos vars.toArray 0 hsize] at hvar
                    have h0' : 0 < vars.length := by simp at hsize; exact hsize
                    have heq : vars.toArray[0] = vars[0] := by simp [List.getElem_toArray]
                    rw [heq] at hvar
                    have hmem : vars[0] ∈ vars := List.getElem_mem h0'
                    obtain ⟨a, b, hab, heq'⟩ := hvars_edge _ hmem
                    rw [heq'] at hvar
                    cases hvar
                  · -- i = 0, j > 0: aux
                    exact haux_bounds i j hi_bound hj_bound idx hvar
                · exact haux_bounds i j hi_bound hj_bound idx hvar
              · subst hlit2
                simp only [Literal.var, Literal.pos] at hvar
                exact haux_bounds (i + 1) j hi1_bound hj_bound idx hvar
            · -- c3: [Literal.pos prevCV, Literal.pos xi1, Literal.neg currCV]
              subst hc3
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hlit
              rcases hlit with hlit1 | hlit2 | hlit3
              · subst hlit1
                simp only [Literal.var, Literal.pos] at hvar
                by_cases hi0 : i = 0
                · by_cases hj0 : j = 0
                  · simp only [hi0, hj0, getCounterVarAux, ↓reduceIte] at hvar
                    rw [getElem!_pos vars.toArray 0 hsize] at hvar
                    have h0' : 0 < vars.length := by simp at hsize; exact hsize
                    have heq : vars.toArray[0] = vars[0] := by simp [List.getElem_toArray]
                    rw [heq] at hvar
                    have hmem : vars[0] ∈ vars := List.getElem_mem h0'
                    obtain ⟨a, b, hab, heq'⟩ := hvars_edge _ hmem
                    rw [heq'] at hvar
                    cases hvar
                  · exact haux_bounds i j hi_bound hj_bound idx hvar
                · exact haux_bounds i j hi_bound hj_bound idx hvar
              · subst hlit2
                simp only [Literal.var, Literal.pos] at hvar
                have hi1 : i + 1 < vars.toArray.size := by simp; omega
                rw [getElem!_pos vars.toArray (i + 1) hi1] at hvar
                have hi1' : i + 1 < vars.length := by simp at hi1; exact hi1
                have heq : vars.toArray[i + 1] = vars[i + 1] := by simp [List.getElem_toArray]
                rw [heq] at hvar
                have hmem : vars[i + 1] ∈ vars := List.getElem_mem hi1'
                obtain ⟨a, b, hab, heq'⟩ := hvars_edge _ hmem
                rw [heq'] at hvar
                cases hvar
              · subst hlit3
                simp only [Literal.var, Literal.neg] at hvar
                exact haux_bounds (i + 1) j hi1_bound hj_bound idx hvar
            · -- incClauses (c4 or c5)
              by_cases hjlt : j < k - 1
              · have hj1_bound : j + 1 < k := by omega
                simp only [hjlt, ↓reduceIte, List.mem_cons, List.mem_nil_iff, or_false] at hincr
                rcases hincr with hc4 | hc5
                · -- c4: [Literal.neg prevCV, Literal.neg xi1, Literal.pos nextCV]
                  subst hc4
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hlit
                  rcases hlit with hlit1 | hlit2 | hlit3
                  · subst hlit1
                    simp only [Literal.var, Literal.neg] at hvar
                    by_cases hi0 : i = 0
                    · by_cases hj0 : j = 0
                      · simp only [hi0, hj0, getCounterVarAux, ↓reduceIte] at hvar
                        rw [getElem!_pos vars.toArray 0 hsize] at hvar
                        have h0' : 0 < vars.length := by simp at hsize; exact hsize
                        have heq : vars.toArray[0] = vars[0] := by simp [List.getElem_toArray]
                        rw [heq] at hvar
                        have hmem : vars[0] ∈ vars := List.getElem_mem h0'
                        obtain ⟨a, b, hab, heq'⟩ := hvars_edge _ hmem
                        rw [heq'] at hvar
                        cases hvar
                      · exact haux_bounds i j hi_bound hj_bound idx hvar
                    · exact haux_bounds i j hi_bound hj_bound idx hvar
                  · subst hlit2
                    simp only [Literal.var, Literal.neg] at hvar
                    have hi1 : i + 1 < vars.toArray.size := by simp; omega
                    rw [getElem!_pos vars.toArray (i + 1) hi1] at hvar
                    have hi1' : i + 1 < vars.length := by simp at hi1; exact hi1
                    have heq : vars.toArray[i + 1] = vars[i + 1] := by simp [List.getElem_toArray]
                    rw [heq] at hvar
                    have hmem : vars[i + 1] ∈ vars := List.getElem_mem hi1'
                    obtain ⟨a, b, hab, heq'⟩ := hvars_edge _ hmem
                    rw [heq'] at hvar
                    cases hvar
                  · subst hlit3
                    simp only [Literal.var, Literal.pos] at hvar
                    exact haux_bounds (i + 1) (j + 1) hi1_bound hj1_bound idx hvar
                · -- c5: [Literal.pos prevCV, Literal.neg nextCV]
                  subst hc5
                  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hlit
                  rcases hlit with hlit1 | hlit2
                  · subst hlit1
                    simp only [Literal.var, Literal.pos] at hvar
                    by_cases hi0 : i = 0
                    · by_cases hj0 : j = 0
                      · simp only [hi0, hj0, getCounterVarAux, ↓reduceIte] at hvar
                        rw [getElem!_pos vars.toArray 0 hsize] at hvar
                        have h0' : 0 < vars.length := by simp at hsize; exact hsize
                        have heq : vars.toArray[0] = vars[0] := by simp [List.getElem_toArray]
                        rw [heq] at hvar
                        have hmem : vars[0] ∈ vars := List.getElem_mem h0'
                        obtain ⟨a, b, hab, heq'⟩ := hvars_edge _ hmem
                        rw [heq'] at hvar
                        cases hvar
                      · exact haux_bounds i j hi_bound hj_bound idx hvar
                    · exact haux_bounds i j hi_bound hj_bound idx hvar
                  · subst hlit2
                    simp only [Literal.var, Literal.neg] at hvar
                    exact haux_bounds (i + 1) (j + 1) hi1_bound hj1_bound idx hvar
              · simp only [hjlt, ↓reduceIte, List.not_mem_nil] at hincr
      · -- Overflow clauses
        unfold seqCounterOverflowClauses at hoverflow
        have hsize_ne0' : vars.toArray.size ≠ 0 := Nat.pos_iff_ne_zero.mp hsize
        simp only [hsize_ne0', hk0, or_false, ↓reduceIte] at hoverflow
        simp only [List.mem_map] at hoverflow
        obtain ⟨i, hi_range, hc_eq⟩ := hoverflow
        simp only [List.mem_range] at hi_range
        subst hc_eq
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hlit
        rcases hlit with hlit1 | hlit2
        · -- Literal.neg (getCV i (k - 1))
          subst hlit1
          simp only [Literal.var, Literal.neg] at hvar
          have hi_bound : i < vars.toArray.size := by simp; omega
          have hk1_bound : k - 1 < k := Nat.sub_lt hk_pos Nat.one_pos
          exact haux_bounds i (k - 1) hi_bound hk1_bound idx hvar
        · -- Literal.neg xi1: edge var
          subst hlit2
          simp only [Literal.var, Literal.neg] at hvar
          have hi1 : i + 1 < vars.toArray.size := by simp; omega
          rw [getElem!_pos vars.toArray (i + 1) hi1] at hvar
          have hi1' : i + 1 < vars.length := by simp at hi1; exact hi1
          have heq : vars.toArray[i + 1] = vars[i + 1] := by simp [List.getElem_toArray]
          rw [heq] at hvar
          have hmem : vars[i + 1] ∈ vars := List.getElem_mem hi1'
          obtain ⟨a, b, hab, heq'⟩ := hvars_edge _ hmem
          rw [heq'] at hvar
          cases hvar

/-- Aux variables in encodeAtLeastK CNF are in range [auxOffset, auxOffset + used).
    This bounds the aux vars used by the sequential counter encoding for at-least-k.
    Requires that vars only contains edge vars (true for vertexEdgeVars). -/
lemma aux_in_encodeAtLeastK {n : Nat} (vars : List (PropVar n)) (k auxOffset : Nat)
    (hvars_edge : ∀ v ∈ vars, ∃ i j h, v = PropVar.edge i j h)
    (c : Clause (PropVar n)) (hc : c ∈ (encodeAtLeastK n vars k auxOffset).1)
    (lit : Literal (PropVar n)) (hlit : lit ∈ c)
    (idx : Nat) (hvar : Literal.var lit = .aux idx) :
    auxOffset ≤ idx ∧ idx < auxOffset + (encodeAtLeastK n vars k auxOffset).2 := by
  unfold encodeAtLeastK at hc ⊢
  by_cases hk0 : k = 0
  · -- k = 0: empty CNF
    simp only [hk0, ↓reduceIte, List.not_mem_nil] at hc
  · by_cases hkgt : k > vars.length
    · -- k > vars.length: CNF is [[]] (empty clause), no literals
      simp only [hk0, hkgt, ↓reduceIte, List.mem_singleton] at hc
      subst hc
      simp only [List.not_mem_nil] at hlit
    · by_cases hkeq : k = vars.length
      · -- k = vars.length: CNF is unit clauses [Literal.pos v] for each v
        simp only [hkeq, ↓reduceIte, Nat.lt_irrefl] at hc
        by_cases hvars0 : vars.length = 0
        · simp only [hvars0, ↓reduceIte, List.not_mem_nil] at hc
        · simp only [hvars0, ↓reduceIte, List.mem_map] at hc
          obtain ⟨v, hv_mem, hc_eq⟩ := hc
          subst hc_eq
          simp only [List.mem_singleton] at hlit
          subst hlit
          simp only [Literal.var, Literal.pos] at hvar
          -- v is edge var, contradiction with aux
          obtain ⟨i, j, h, hv_eq⟩ := hvars_edge v hv_mem
          rw [hv_eq] at hvar
          cases hvar
      · -- Main case: seqCounterBaseClauses ++ [atLeastClause]
        have hlen : ¬(k > vars.length) := hkgt
        have hneq : k ≠ vars.length := hkeq
        have hk_pos : k > 0 := Nat.pos_iff_ne_zero.mpr hk0
        have hlen_gt_k : vars.length > k := by omega
        have hlen0 : vars.length ≠ 0 := by omega
        simp only [hk0, hlen, hneq, ↓reduceIte] at hc ⊢
        simp only [List.mem_append, List.mem_singleton] at hc
        -- Array size facts
        have hsize : vars.toArray.size > 0 := by simp; omega
        have hsize_eq : vars.toArray.size = vars.length := by simp
        have hsize_ne0 : vars.toArray.size ≠ 0 := Nat.pos_iff_ne_zero.mp hsize
        have hmem_transfer : ∀ i' (hi : i' < vars.toArray.size), vars.toArray[i']'hi ∈ vars := by
          intro i' hi
          have hmem : vars.toArray[i']'hi ∈ vars.toArray := Array.getElem_mem hi
          rw [← List.mem_toArray]
          exact hmem
        -- Helper: getCounterVarAux returns aux or vars[0] (at row=0, col=0)
        have hcv_aux_or_vars0 : ∀ row col,
            (∃ aidx, getCounterVarAux n vars.toArray k auxOffset row col = PropVar.aux aidx) ∨
            (row = 0 ∧ col = 0 ∧ getCounterVarAux n vars.toArray k auxOffset row col = vars.toArray[0]!) := by
          intro row col
          unfold getCounterVarAux
          split_ifs with hrow hcol
          · right; exact ⟨hrow, hcol, rfl⟩
          · left; exact ⟨_, rfl⟩
          · left; exact ⟨_, rfl⟩
        have hvars_arr_edge : ∀ i' (hi : i' < vars.toArray.size), ∃ a b hab, vars.toArray[i'] = PropVar.edge a b hab := by
          intro i' hi
          have hi' : i' < vars.length := by simp at hi; exact hi
          have heq : vars.toArray[i'] = vars[i'] := by simp [List.getElem_toArray]
          rw [heq]
          have hmem : vars[i'] ∈ vars := List.getElem_mem hi'
          exact hvars_edge _ hmem
        have haux_bounds : ∀ row col (hrow : row < vars.toArray.size) (hcol : col < k) aidx,
            getCounterVarAux n vars.toArray k auxOffset row col = .aux aidx →
            auxOffset ≤ aidx ∧ aidx < auxOffset + ((k - 1) + (vars.length - 1) * k) := by
          intro row col hrow hcol aidx haux
          rw [← hsize_eq]
          have h := getCounterVarAux_aux_bounds vars.toArray k auxOffset row col hk_pos hsize hrow hcol hvars_arr_edge aidx haux
          constructor
          · exact h.1
          · have : auxOffset + (k - 1) + (vars.toArray.size - 1) * k =
                   auxOffset + ((k - 1) + (vars.toArray.size - 1) * k) := by omega
            omega
        rcases hc with hbase | hatLeast
        · -- c ∈ seqCounterBaseClauses: same as aux_in_encodeAtMostK
          unfold seqCounterBaseClauses at hbase
          have hcond : ¬(vars.toArray.size = 0 ∨ k = 0) := by
            intro h; rcases h with h1 | h2
            · exact hsize_ne0 h1
            · exact hk0 h2
          simp only [hcond, ↓reduceIte, List.mem_append] at hbase
          rcases hbase with hinit | htransfer
          · -- initClauses: only aux vars
            simp only [List.mem_map] at hinit
            obtain ⟨jval, hj_range, hc_eq⟩ := hinit
            simp only [List.mem_range] at hj_range
            subst hc_eq
            simp only [List.mem_singleton] at hlit
            subst hlit
            simp only [Literal.var, Literal.neg] at hvar
            -- The aux idx is auxOffset + (jval + 1) - 1 = auxOffset + jval
            simp only [PropVar.aux.injEq] at hvar
            subst hvar
            constructor <;> omega
          · -- transferClauses: same structure as aux_in_encodeAtMostK
            simp only [List.mem_flatMap] at htransfer
            obtain ⟨i', hi_range, hc_in_i⟩ := htransfer
            simp only [List.mem_range] at hi_range
            simp only [List.mem_append, List.mem_singleton] at hc_in_i
            rcases hc_in_i with hc1 | hjclauses
            · -- c1: [Literal.neg xi1, Literal.pos (getCV (i'+1) 0)]
              subst hc1
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hlit
              rcases hlit with hlit_neg | hlit_pos
              · -- Literal.neg (vars.toArray[i'+1]!) - edge var
                subst hlit_neg
                simp only [Literal.var, Literal.neg] at hvar
                have hi1 : i' + 1 < vars.toArray.size := by simp; omega
                rw [getElem!_pos vars.toArray (i' + 1) hi1] at hvar
                have hi1' : i' + 1 < vars.length := by simp at hi1; exact hi1
                have heq : vars.toArray[i' + 1] = vars[i' + 1] := by simp [List.getElem_toArray]
                rw [heq] at hvar
                have hmem : vars[i' + 1] ∈ vars := List.getElem_mem hi1'
                obtain ⟨a, b, hab, heq'⟩ := hvars_edge _ hmem
                rw [heq'] at hvar
                cases hvar
              · -- Literal.pos (getCV (i'+1) 0) - aux or vars[0]
                subst hlit_pos
                simp only [Literal.var, Literal.pos] at hvar
                have hi1 : i' + 1 < vars.toArray.size := by simp; omega
                exact haux_bounds (i' + 1) 0 hi1 hk_pos idx hvar
            · -- jClauses
              simp only [List.mem_flatMap] at hjclauses
              obtain ⟨jval, hjval_range, hc_in_j⟩ := hjclauses
              simp only [List.mem_range] at hjval_range
              simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hc_in_j
              let getCV := getCounterVarAux n vars.toArray k auxOffset
              let xi1 := vars.toArray[i' + 1]!
              have hi_bound : i' < vars.toArray.size := by simp; omega
              have hi1_bound : i' + 1 < vars.toArray.size := by simp; omega
              have hj_bound : jval < k := hjval_range
              have hxi1_mem : xi1 ∈ vars := by
                simp only [xi1, getElem!_pos vars.toArray (i' + 1) hi1_bound]
                exact hmem_transfer (i' + 1) hi1_bound
              have hcv_edge_vars0 : ∀ r c', (∃ i'' j'' h'', getCV r c' = .edge i'' j'' h'') →
                  getCV r c' ∈ vars := by
                intro r c' ⟨i'', j'', h'', heq⟩
                simp only [getCV] at heq ⊢
                rcases hcv_aux_or_vars0 r c' with ⟨aidx, haux⟩ | ⟨hrow0, hcol0, hvars0⟩
                · rw [haux] at heq; cases heq
                · rw [hvars0]
                  have h0 : 0 < vars.toArray.size := hsize
                  rw [getElem!_pos vars.toArray 0 h0]
                  exact hmem_transfer 0 h0
              have hcv_edge_mem : ∀ r c' i' j' (h' : i' < j'), getCV r c' = PropVar.edge i' j' h' → PropVar.edge i' j' h' ∈ vars := by
                intro r c' i' j' h' heq
                have hmem := hcv_edge_vars0 r c' ⟨i', j', h', heq⟩
                rw [heq] at hmem; exact hmem
              have hxi1_edge_mem : ∀ i' j' (h' : i' < j'), xi1 = PropVar.edge i' j' h' → PropVar.edge i' j' h' ∈ vars := by
                intro i' j' h' heq; rw [← heq]; exact hxi1_mem
              by_cases hjlt : jval < k - 1
              · simp only [hjlt, ↓reduceIte, List.mem_cons, List.mem_nil_iff, or_false] at hc_in_j
                rcases hc_in_j with (hceq | hceq) | (hceq | hceq) <;>
                  (subst hceq; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hlit)
                -- c2: [neg prevCV, pos currCV]
                · rcases hlit with h' | h'
                  · -- neg prevCV
                    subst h'
                    simp only [Literal.var, Literal.neg] at hvar
                    rcases hcv_aux_or_vars0 i' jval with ⟨aidx, haux⟩ | ⟨hrow0, hcol0, hvars0⟩
                    · rw [haux] at hvar; cases hvar
                      exact haux_bounds i' jval hi_bound hj_bound idx haux
                    · rw [hvars0] at hvar
                      have h0 : 0 < vars.toArray.size := hsize
                      rw [getElem!_pos vars.toArray 0 h0] at hvar
                      have h0' : 0 < vars.length := by simp at hsize; exact hsize
                      have heq : vars.toArray[0] = vars[0] := by simp [List.getElem_toArray]
                      rw [heq] at hvar
                      have hmem : vars[0] ∈ vars := List.getElem_mem h0'
                      obtain ⟨a, b, hab, heq'⟩ := hvars_edge _ hmem
                      rw [heq'] at hvar
                      cases hvar
                  · -- pos currCV
                    subst h'
                    simp only [Literal.var, Literal.pos] at hvar
                    exact haux_bounds (i' + 1) jval hi1_bound hj_bound idx hvar
                -- c3: [pos prevCV, pos xi1, neg currCV]
                · rcases hlit with h' | h' | h'
                  · subst h'
                    simp only [Literal.var, Literal.pos] at hvar
                    rcases hcv_aux_or_vars0 i' jval with ⟨aidx, haux⟩ | ⟨hrow0, hcol0, hvars0⟩
                    · rw [haux] at hvar; cases hvar
                      exact haux_bounds i' jval hi_bound hj_bound idx haux
                    · rw [hvars0] at hvar
                      have h0 : 0 < vars.toArray.size := hsize
                      rw [getElem!_pos vars.toArray 0 h0] at hvar
                      have heq : vars.toArray[0] = vars[0] := by simp [List.getElem_toArray]
                      rw [heq] at hvar
                      have hmem : vars[0] ∈ vars := List.getElem_mem (by simp at hsize; exact hsize)
                      obtain ⟨a, b, hab, heq'⟩ := hvars_edge _ hmem
                      rw [heq'] at hvar
                      cases hvar
                  · subst h'
                    simp only [Literal.var, Literal.pos] at hvar
                    obtain ⟨a, b, hab, heq'⟩ := hvars_edge xi1 hxi1_mem
                    simp only [xi1] at heq'
                    rw [heq'] at hvar
                    cases hvar
                  · subst h'
                    simp only [Literal.var, Literal.neg] at hvar
                    exact haux_bounds (i' + 1) jval hi1_bound hj_bound idx hvar
                -- c4: [neg prevCV, neg xi1, pos nextCV]
                · have hj1_bound : jval + 1 < k := by omega
                  rcases hlit with h' | h' | h'
                  · subst h'
                    simp only [Literal.var, Literal.neg] at hvar
                    rcases hcv_aux_or_vars0 i' jval with ⟨aidx, haux⟩ | ⟨hrow0, hcol0, hvars0⟩
                    · rw [haux] at hvar; cases hvar
                      exact haux_bounds i' jval hi_bound hj_bound idx haux
                    · rw [hvars0] at hvar
                      have h0 : 0 < vars.toArray.size := hsize
                      rw [getElem!_pos vars.toArray 0 h0] at hvar
                      have heq : vars.toArray[0] = vars[0] := by simp [List.getElem_toArray]
                      rw [heq] at hvar
                      have hmem : vars[0] ∈ vars := List.getElem_mem (by simp at hsize; exact hsize)
                      obtain ⟨a, b, hab, heq'⟩ := hvars_edge _ hmem
                      rw [heq'] at hvar
                      cases hvar
                  · subst h'
                    simp only [Literal.var, Literal.neg] at hvar
                    obtain ⟨a, b, hab, heq'⟩ := hvars_edge xi1 hxi1_mem
                    simp only [xi1] at heq'
                    rw [heq'] at hvar
                    cases hvar
                  · subst h'
                    simp only [Literal.var, Literal.pos] at hvar
                    exact haux_bounds (i' + 1) (jval + 1) hi1_bound hj1_bound idx hvar
                -- c5: [pos prevCV, neg nextCV]
                · have hj1_bound : jval + 1 < k := by omega
                  rcases hlit with h' | h'
                  · subst h'
                    simp only [Literal.var, Literal.pos] at hvar
                    rcases hcv_aux_or_vars0 i' jval with ⟨aidx, haux⟩ | ⟨hrow0, hcol0, hvars0⟩
                    · rw [haux] at hvar; cases hvar
                      exact haux_bounds i' jval hi_bound hj_bound idx haux
                    · rw [hvars0] at hvar
                      have h0 : 0 < vars.toArray.size := hsize
                      rw [getElem!_pos vars.toArray 0 h0] at hvar
                      have heq : vars.toArray[0] = vars[0] := by simp [List.getElem_toArray]
                      rw [heq] at hvar
                      have hmem : vars[0] ∈ vars := List.getElem_mem (by simp at hsize; exact hsize)
                      obtain ⟨a, b, hab, heq'⟩ := hvars_edge _ hmem
                      rw [heq'] at hvar
                      cases hvar
                  · subst h'
                    simp only [Literal.var, Literal.neg] at hvar
                    exact haux_bounds (i' + 1) (jval + 1) hi1_bound hj1_bound idx hvar
              · simp only [hjlt, ↓reduceIte, List.not_mem_nil, or_false] at hc_in_j
                rcases hc_in_j with hceq | hceq <;>
                  (subst hceq; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hlit)
                -- c2: [neg prevCV, pos currCV]
                · rcases hlit with h' | h'
                  · subst h'
                    simp only [Literal.var, Literal.neg] at hvar
                    rcases hcv_aux_or_vars0 i' jval with ⟨aidx, haux⟩ | ⟨hrow0, hcol0, hvars0⟩
                    · rw [haux] at hvar; cases hvar
                      exact haux_bounds i' jval hi_bound hj_bound idx haux
                    · rw [hvars0] at hvar
                      have h0 : 0 < vars.toArray.size := hsize
                      rw [getElem!_pos vars.toArray 0 h0] at hvar
                      have heq : vars.toArray[0] = vars[0] := by simp [List.getElem_toArray]
                      rw [heq] at hvar
                      have hmem : vars[0] ∈ vars := List.getElem_mem (by simp at hsize; exact hsize)
                      obtain ⟨a, b, hab, heq'⟩ := hvars_edge _ hmem
                      rw [heq'] at hvar
                      cases hvar
                  · subst h'
                    simp only [Literal.var, Literal.pos] at hvar
                    exact haux_bounds (i' + 1) jval hi1_bound hj_bound idx hvar
                -- c3: [pos prevCV, pos xi1, neg currCV]
                · rcases hlit with h' | h' | h'
                  · subst h'
                    simp only [Literal.var, Literal.pos] at hvar
                    rcases hcv_aux_or_vars0 i' jval with ⟨aidx, haux⟩ | ⟨hrow0, hcol0, hvars0⟩
                    · rw [haux] at hvar; cases hvar
                      exact haux_bounds i' jval hi_bound hj_bound idx haux
                    · rw [hvars0] at hvar
                      have h0 : 0 < vars.toArray.size := hsize
                      rw [getElem!_pos vars.toArray 0 h0] at hvar
                      have heq : vars.toArray[0] = vars[0] := by simp [List.getElem_toArray]
                      rw [heq] at hvar
                      have hmem : vars[0] ∈ vars := List.getElem_mem (by simp at hsize; exact hsize)
                      obtain ⟨a, b, hab, heq'⟩ := hvars_edge _ hmem
                      rw [heq'] at hvar
                      cases hvar
                  · subst h'
                    simp only [Literal.var, Literal.pos] at hvar
                    obtain ⟨a, b, hab, heq'⟩ := hvars_edge xi1 hxi1_mem
                    simp only [xi1] at heq'
                    rw [heq'] at hvar
                    cases hvar
                  · subst h'
                    simp only [Literal.var, Literal.neg] at hvar
                    exact haux_bounds (i' + 1) jval hi1_bound hj_bound idx hvar
        · -- c = atLeastClause = [Literal.pos finalCV]
          subst hatLeast
          simp only [List.mem_singleton] at hlit
          subst hlit
          simp only [Literal.var, Literal.pos] at hvar
          simp only [PropVar.aux.injEq] at hvar
          subst hvar
          constructor
          · omega
          · have hlen_ge2 : vars.length ≥ 2 := by omega
            have h1 : (vars.length - 2 + 1) = vars.length - 1 := by omega
            have h2 : (vars.length - 2 + 1) * k = (vars.length - 2) * k + k := by
              rw [Nat.add_mul]; simp only [Nat.one_mul]
            rw [← h1, h2]
            omega

/-- Completeness for single vertex: degree bound implies vertex CNF satisfiable -/
theorem encodeMaxDegreeVertex_complete (n : Nat) (v : Fin n) (d : Nat)
    (σ : Assignment n) (auxOffset : Nat)
    (hbound : (PropGraph.fromAssignment σ).toSimpleGraph.degree v ≤ d) :
    ∃ σ', (∀ i j h, σ' (.edge i j h) = σ (.edge i j h)) ∧
          CNF.eval σ' (encodeMaxDegreeVertex n v d auxOffset).1 = true := by
  unfold encodeMaxDegreeVertex
  have hcount : ((vertexEdgeVars n v).map σ).countP id ≤ d := by
    rw [vertexEdgeVars_count_eq_degree]
    exact hbound
  have hvars_edge := vertexEdgeVars_all_edge n v
  obtain ⟨σ', hagree_vars, hsat⟩ := encodeAtMostK_complete σ (vertexEdgeVars n v) d auxOffset
    hcount hvars_edge
  let σ'' := combineEdgeAux σ σ'
  refine ⟨σ'', ?_, ?_⟩
  · intro i j h
    exact combineEdgeAux_edge σ σ' i j h
  · have hagree : ∀ c ∈ (encodeAtMostK n (vertexEdgeVars n v) d auxOffset).1,
        ∀ lit ∈ c, σ'' (Literal.var lit) = σ' (Literal.var lit) := by
      intro c hc lit hlit
      match hv : Literal.var lit with
      | .edge i j h =>
        simp only [σ'', combineEdgeAux]
        have hedge_in_vars : PropVar.edge i j h ∈ vertexEdgeVars n v :=
          edge_in_encodeAtMostK (vertexEdgeVars n v) d auxOffset c hc lit hlit i j h hv
        rw [← hagree_vars (.edge i j h) hedge_in_vars]
      | .aux idx =>
        -- Aux variable: σ'' uses σ' on aux vars
        simp only [σ'', combineEdgeAux]
    rw [CNF.eval_eq_of_agree σ'' σ' _ hagree]
    exact hsat

/-- Combine two aux assignments at a split point: use σ1 for idx < split, σ2 otherwise -/
def combineAuxAtSplit (σ_edges σ1 σ2 : Assignment n) (split : Nat) : Assignment n := fun v =>
  match v with
  | .edge i j h => σ_edges (.edge i j h)
  | .aux idx => if idx < split then σ1 (.aux idx) else σ2 (.aux idx)

lemma combineAuxAtSplit_edge (σ_edges σ1 σ2 : Assignment n) (split : Nat)
    (i j : Fin n) (h : i < j) :
    combineAuxAtSplit σ_edges σ1 σ2 split (.edge i j h) = σ_edges (.edge i j h) := rfl

lemma combineAuxAtSplit_aux_lt (σ_edges σ1 σ2 : Assignment n) (split idx : Nat)
    (h : idx < split) :
    combineAuxAtSplit σ_edges σ1 σ2 split (.aux idx) = σ1 (.aux idx) := by
  simp only [combineAuxAtSplit, h, ↓reduceIte]

lemma combineAuxAtSplit_aux_ge (σ_edges σ1 σ2 : Assignment n) (split idx : Nat)
    (h : idx ≥ split) :
    combineAuxAtSplit σ_edges σ1 σ2 split (.aux idx) = σ2 (.aux idx) := by
  simp only [combineAuxAtSplit, Nat.not_lt.mpr h, ↓reduceIte]

/-- Aux variables in encodeMaxDegree_fold CNF (empty acc) are >= auxOffset.
    Direct proof by induction without the problematic general accumulator version. -/
lemma aux_in_encodeMaxDegree_fold' {n d : Nat} (vs : List (Fin n)) (auxOffset : Nat)
    (c : Clause (PropVar n)) (hc : c ∈ (encodeMaxDegree_fold n d vs [] auxOffset).1)
    (lit : Literal (PropVar n)) (hlit : lit ∈ c)
    (idx : Nat) (hvar : Literal.var lit = .aux idx) :
    idx ≥ auxOffset := by
  induction vs generalizing auxOffset with
  | nil =>
    -- Empty list: CNF is empty, so hc is absurd
    simp only [encodeMaxDegree_fold_nil, List.not_mem_nil] at hc
  | cons v vs ih =>
    -- Use encodeMaxDegree_fold_cons to split
    rw [encodeMaxDegree_fold_cons] at hc
    simp only [List.mem_append] at hc
    rcases hc with hc_v | hc_vs
    · -- c ∈ vertex v's CNF: aux vars in [auxOffset, auxOffset + used)
      have hvars_edge := vertexEdgeVars_all_edge n v
      unfold encodeMaxDegreeVertex at hc_v
      have ⟨hidx_ge, _⟩ := aux_in_encodeAtMostK (vertexEdgeVars n v) d auxOffset
        hvars_edge c hc_v lit hlit idx hvar
      exact hidx_ge
    · -- c ∈ fold of vs: aux vars >= newOffset >= auxOffset
      let newOffset := auxOffset + (encodeMaxDegreeVertex n v d auxOffset).2
      have h := ih newOffset hc_vs
      omega

/-- Completeness for the fold structure -/
lemma encodeMaxDegree_fold_complete (n d : Nat) (σ : Assignment n)
    (vs : List (Fin n)) (initOffset : Nat)
    (hbound : ∀ v ∈ vs, (PropGraph.fromAssignment σ).toSimpleGraph.degree v ≤ d) :
    ∃ σ', (∀ i j h, σ' (.edge i j h) = σ (.edge i j h)) ∧
          CNF.eval σ' (encodeMaxDegree_fold n d vs [] initOffset).1 = true := by
  induction vs generalizing initOffset with
  | nil =>
    exact ⟨σ, fun _ _ _ => rfl, rfl⟩
  | cons v vs ih =>
    have hv_bound : (PropGraph.fromAssignment σ).toSimpleGraph.degree v ≤ d :=
      hbound v List.mem_cons_self
    obtain ⟨σ_v, hσ_v_edge, hσ_v_sat⟩ := encodeMaxDegreeVertex_complete n v d σ initOffset hv_bound
    let newOffset := initOffset + (encodeMaxDegreeVertex n v d initOffset).2
    have hvs_bound : ∀ v' ∈ vs, (PropGraph.fromAssignment σ).toSimpleGraph.degree v' ≤ d :=
      fun v' hv' => hbound v' (List.mem_cons_of_mem _ hv')
    obtain ⟨σ_vs, hσ_vs_edge, hσ_vs_sat⟩ := ih newOffset hvs_bound
    let σ_combined := combineAuxAtSplit σ σ_v σ_vs newOffset
    refine ⟨σ_combined, ?_, ?_⟩
    · intro i j h
      exact combineAuxAtSplit_edge σ σ_v σ_vs newOffset i j h
    · rw [encodeMaxDegree_fold_cons]
      rw [CNF.eval_append, Bool.and_eq_true]
      constructor
      · have hagree_v : ∀ c ∈ (encodeMaxDegreeVertex n v d initOffset).1,
            ∀ lit ∈ c, σ_combined (Literal.var lit) = σ_v (Literal.var lit) := by
          intro c hc lit hlit
          match hv : Literal.var lit with
          | .edge i j h =>
            simp only [σ_combined, combineAuxAtSplit_edge, hσ_v_edge]
          | .aux idx =>
            simp only [σ_combined]
            have hvars_edge := vertexEdgeVars_all_edge n v
            unfold encodeMaxDegreeVertex at hc
            have ⟨_, hidx_lt⟩ := aux_in_encodeAtMostK (vertexEdgeVars n v) d initOffset
              hvars_edge c hc lit hlit idx hv
            rw [combineAuxAtSplit_aux_lt σ σ_v σ_vs newOffset idx hidx_lt]
        rw [CNF.eval_eq_of_agree σ_combined σ_v _ hagree_v]
        exact hσ_v_sat
      · have hagree_vs : ∀ c ∈ (encodeMaxDegree_fold n d vs [] newOffset).1,
            ∀ lit ∈ c, σ_combined (Literal.var lit) = σ_vs (Literal.var lit) := by
          intro c hc lit hlit
          match hv : Literal.var lit with
          | .edge i j h =>
            simp only [σ_combined, combineAuxAtSplit_edge, hσ_vs_edge]
          | .aux idx =>
            simp only [σ_combined]
            have hidx_ge : idx ≥ newOffset :=
              aux_in_encodeMaxDegree_fold' vs newOffset c hc lit hlit idx hv
            rw [combineAuxAtSplit_aux_ge σ σ_v σ_vs newOffset idx hidx_ge]
        rw [CNF.eval_eq_of_agree σ_combined σ_vs _ hagree_vs]
        exact hσ_vs_sat

/-- Completeness for max degree: degree bound implies CNF satisfiable.
    Returns an extended assignment that agrees on edges and satisfies the CNF.
    Note: This proof depends on encodeAtMostK_complete from SequentialCounterProof.lean -/
theorem encodeMaxDegree_complete (n : Nat) (d : Nat) (σ : Assignment n)
    (hbound : ∀ v, (PropGraph.fromAssignment σ).toSimpleGraph.degree v ≤ d) :
    ∃ σ', (∀ i j h, σ' (.edge i j h) = σ (.edge i j h)) ∧
          CNF.eval σ' (encodeMaxDegree n d) = true := by
  rw [encodeMaxDegree_eq_fold]
  exact encodeMaxDegree_fold_complete n d σ (List.finRange n) 0 (fun v _ => hbound v)

/-! ## Maximum Degree Correctness -/

/-- Correctness at satisfiability level: CNF satisfiable iff there exists a graph with max degree ≤ d.
    Forward: any satisfying assignment gives a graph with degree bound.
    Backward: any graph with degree bound can be extended to satisfy the CNF. -/
theorem encodeMaxDegree_satisfiable_iff (n : Nat) (d : Nat) :
    (∃ σ : Assignment n, CNF.eval σ (encodeMaxDegree n d) = true) ↔
    (∃ σ : Assignment n, ∀ v, (PropGraph.fromAssignment σ).toSimpleGraph.degree v ≤ d) := by
  constructor
  · -- Forward: satisfying assignment → graph with degree bound
    intro ⟨σ, hsat⟩
    exact ⟨σ, encodeMaxDegree_sound n d σ hsat⟩
  · -- Backward: graph with degree bound → satisfying assignment exists
    intro ⟨σ, hbound⟩
    obtain ⟨σ', _, hsat⟩ := encodeMaxDegree_complete n d σ hbound
    exact ⟨σ', hsat⟩

/-! ## Minimum Degree Soundness -/

/-! ### Structural Lemmas for encodeMinDegree -/

/-- The foldl for encodeMinDegree produces a CNF and offset -/
def encodeMinDegree_fold (n d : Nat) (vs : List (Fin n)) (init : CNF (PropVar n)) (initOffset : Nat) :
    CNF (PropVar n) × Nat :=
  vs.foldl (fun (acc, offset) v =>
    let (cnf, used) := encodeMinDegreeVertex n v d offset
    (acc ++ cnf, offset + used)) (init, initOffset)

/-- Unfolding encodeMinDegree_fold for nil case -/
@[simp] lemma encodeMinDegree_fold_nil (n d : Nat) (init : CNF (PropVar n)) (initOffset : Nat) :
    encodeMinDegree_fold n d [] init initOffset = (init, initOffset) := rfl

/-- Unfolding encodeMinDegree_fold for cons case -/
lemma encodeMinDegree_fold_cons' (n d : Nat) (v : Fin n) (vs : List (Fin n))
    (init : CNF (PropVar n)) (initOffset : Nat) :
    encodeMinDegree_fold n d (v :: vs) init initOffset =
    encodeMinDegree_fold n d vs (init ++ (encodeMinDegreeVertex n v d initOffset).1)
                                (initOffset + (encodeMinDegreeVertex n v d initOffset).2) := rfl

/-- The first component of encodeMinDegree_fold is the concatenation of init with all vertex CNFs -/
lemma encodeMinDegree_fold_result (n d : Nat) (vs : List (Fin n)) (init : CNF (PropVar n)) (initOffset : Nat) :
    (encodeMinDegree_fold n d vs init initOffset).1 =
    init ++ (encodeMinDegree_fold n d vs [] initOffset).1 := by
  induction vs generalizing init initOffset with
  | nil => simp
  | cons v vs ih =>
    rw [encodeMinDegree_fold_cons', encodeMinDegree_fold_cons']
    simp only [List.nil_append]
    let cnf_v := (encodeMinDegreeVertex n v d initOffset).1
    let newOffset := initOffset + (encodeMinDegreeVertex n v d initOffset).2
    rw [ih (init := init ++ cnf_v) (initOffset := newOffset)]
    rw [ih (init := cnf_v) (initOffset := newOffset)]
    simp only [List.append_assoc]

/-- For a cons list, the result includes the first vertex's CNF -/
lemma encodeMinDegree_fold_cons (n d : Nat) (v : Fin n) (vs : List (Fin n)) (initOffset : Nat) :
    (encodeMinDegree_fold n d (v :: vs) [] initOffset).1 =
    (encodeMinDegreeVertex n v d initOffset).1 ++
    (encodeMinDegree_fold n d vs [] (initOffset + (encodeMinDegreeVertex n v d initOffset).2)).1 := by
  rw [encodeMinDegree_fold_cons']
  rw [encodeMinDegree_fold_result]
  simp only [List.nil_append]

/-- Key lemma: for any v in the list, its CNF is a subset of the fold result -/
lemma encodeMinDegree_fold_vertex_subset (n d : Nat) (vs : List (Fin n)) (initOffset : Nat)
    (v : Fin n) (hv : v ∈ vs) :
    ∃ offset, (encodeMinDegreeVertex n v d offset).1 ⊆ (encodeMinDegree_fold n d vs [] initOffset).1 := by
  induction vs generalizing initOffset with
  | nil => simp at hv
  | cons w ws ih =>
    cases List.mem_cons.mp hv with
    | inl heq =>
      subst heq
      use initOffset
      rw [encodeMinDegree_fold_cons]
      exact List.subset_append_left _ _
    | inr hmem =>
      let newOffset := initOffset + (encodeMinDegreeVertex n w d initOffset).2
      obtain ⟨offset, hsub⟩ := ih newOffset hmem
      use offset
      rw [encodeMinDegree_fold_cons]
      exact List.subset_append_of_subset_right _ hsub

/-- encodeMinDegree equals the fold result -/
lemma encodeMinDegree_eq_fold (n d : Nat) :
    encodeMinDegree n d = (encodeMinDegree_fold n d (List.finRange n) [] 0).1 := by
  unfold encodeMinDegree encodeMinDegree_fold
  rfl

/-- For any vertex v, its CNF is contained in encodeMinDegree -/
lemma encodeMinDegree_vertex_subset (n d : Nat) (v : Fin n) :
    ∃ offset, (encodeMinDegreeVertex n v d offset).1 ⊆ encodeMinDegree n d := by
  rw [encodeMinDegree_eq_fold]
  exact encodeMinDegree_fold_vertex_subset n d (List.finRange n) 0 v (List.mem_finRange v)

/-- Aux variables in encodeMinDegree_fold CNF (empty acc) are >= auxOffset. -/
lemma aux_in_encodeMinDegree_fold' {n d : Nat} (vs : List (Fin n)) (auxOffset : Nat)
    (c : Clause (PropVar n)) (hc : c ∈ (encodeMinDegree_fold n d vs [] auxOffset).1)
    (lit : Literal (PropVar n)) (hlit : lit ∈ c)
    (idx : Nat) (hvar : Literal.var lit = .aux idx) :
    idx ≥ auxOffset := by
  induction vs generalizing auxOffset with
  | nil =>
    simp only [encodeMinDegree_fold_nil, List.not_mem_nil] at hc
  | cons v vs ih =>
    rw [encodeMinDegree_fold_cons] at hc
    simp only [List.mem_append] at hc
    rcases hc with hc_v | hc_vs
    · -- c ∈ vertex v's CNF: aux vars in [auxOffset, auxOffset + used)
      have hvars_edge := vertexEdgeVars_all_edge n v
      unfold encodeMinDegreeVertex at hc_v
      have ⟨hidx_ge, _⟩ := aux_in_encodeAtLeastK (vertexEdgeVars n v) d auxOffset
        hvars_edge c hc_v lit hlit idx hvar
      exact hidx_ge
    · -- c ∈ fold of vs: aux vars >= newOffset >= auxOffset
      let newOffset := auxOffset + (encodeMinDegreeVertex n v d auxOffset).2
      have h := ih newOffset hc_vs
      omega

/-- Soundness for single vertex: CNF satisfied implies degree ≥ d -/
theorem encodeMinDegreeVertex_sound (n : Nat) (v : Fin n) (d : Nat)
    (σ : Assignment n) (auxOffset : Nat)
    (hsat : CNF.eval σ (encodeMinDegreeVertex n v d auxOffset).1 = true) :
    d ≤ (PropGraph.fromAssignment σ).toSimpleGraph.degree v := by
  unfold encodeMinDegreeVertex at hsat
  have hcount := encodeAtLeastK_sound σ (vertexEdgeVars n v) d auxOffset hsat
  rw [vertexEdgeVars_count_eq_degree] at hcount
  exact hcount

/-- Soundness for min degree: CNF satisfied implies min degree ≥ d -/
theorem encodeMinDegree_sound (n : Nat) (d : Nat) (σ : Assignment n)
    (hsat : CNF.eval σ (encodeMinDegree n d) = true) :
    ∀ v, d ≤ (PropGraph.fromAssignment σ).toSimpleGraph.degree v := by
  intro v
  obtain ⟨offset, hsub⟩ := encodeMinDegree_vertex_subset n d v
  have hsat_v : CNF.eval σ (encodeMinDegreeVertex n v d offset).1 = true :=
    CNF.eval_subset hsub hsat
  exact encodeMinDegreeVertex_sound n v d σ offset hsat_v

/-! ## Minimum Degree Completeness -/

/-- Edge variables in encodeAtLeastK CNF come from the input vars list.
    This mirrors edge_in_encodeAtMostK for the at-least-k encoding. -/
lemma edge_in_encodeAtLeastK {n : Nat} (vars : List (PropVar n)) (k auxOffset : Nat)
    (c : Clause (PropVar n)) (hc : c ∈ (encodeAtLeastK n vars k auxOffset).1)
    (lit : Literal (PropVar n)) (hlit : lit ∈ c)
    (i j : Fin n) (h : i < j) (hvar : Literal.var lit = .edge i j h) :
    PropVar.edge i j h ∈ vars := by
  unfold encodeAtLeastK at hc
  by_cases hk0 : k = 0
  · simp only [hk0, ↓reduceIte, List.not_mem_nil] at hc
  · by_cases hkgt : k > vars.length
    · simp only [hk0, hkgt, ↓reduceIte] at hc
      simp only [List.mem_singleton] at hc
      subst hc
      simp only [List.not_mem_nil] at hlit
    · by_cases hkeq : k = vars.length
      · simp only [hkeq, ↓reduceIte, Nat.lt_irrefl] at hc
        by_cases hvars0 : vars.length = 0
        · simp only [hvars0, ↓reduceIte, List.not_mem_nil] at hc
        · simp only [hvars0, ↓reduceIte] at hc
          simp only [List.mem_map] at hc
          obtain ⟨v, hv_mem, hc_eq⟩ := hc
          subst hc_eq
          simp only [List.mem_singleton] at hlit
          subst hlit
          simp only [Literal.var, Literal.pos] at hvar
          rw [← hvar]; exact hv_mem
      · -- Full encoding case
        have hlen : ¬(k > vars.length) := hkgt
        have hneq : k ≠ vars.length := hkeq
        simp only [hk0, hlen, hneq, ↓reduceIte] at hc
        -- seqCounterBaseClauses ++ [atLeastClause]
        rcases List.mem_append.mp hc with hbase | hatLeast
        · -- Base clauses - same structural property as encodeAtMostK
          unfold seqCounterBaseClauses at hbase
          have hlen0 : vars.length ≠ 0 := by omega
          simp only [List.size_toArray, hlen0, false_or, hk0, ↓reduceIte, List.mem_append] at hbase
          -- Helpers
          have hsize : vars.toArray.size > 0 := by simp; omega
          have hsize_eq : vars.toArray.size = vars.length := by simp
          have hmem_transfer : ∀ idx (hidx : idx < vars.toArray.size), vars.toArray[idx]'hidx ∈ vars := by
            intro idx hidx
            have hmem : vars.toArray[idx]'hidx ∈ vars.toArray := Array.getElem_mem hidx
            rw [← List.mem_toArray]
            exact hmem
          have hcv_aux_or_vars0 : ∀ row col,
              (∃ idx, getCounterVarAux n vars.toArray k auxOffset row col = PropVar.aux idx) ∨
              (row = 0 ∧ col = 0 ∧ getCounterVarAux n vars.toArray k auxOffset row col = vars.toArray[0]!) := by
            intro row col
            unfold getCounterVarAux
            split_ifs with hrow hcol
            · right; exact ⟨hrow, hcol, rfl⟩
            · left; exact ⟨_, rfl⟩
            · left; exact ⟨_, rfl⟩
          rcases hbase with hinit | htransfer
          · -- initClauses: only aux vars
            simp only [List.mem_map] at hinit
            obtain ⟨jval, _, hc_eq⟩ := hinit
            subst hc_eq
            simp only [List.mem_singleton] at hlit
            subst hlit
            simp only [Literal.var, Literal.neg] at hvar
            cases hvar
          · -- transferClauses
            simp only [List.mem_flatMap] at htransfer
            obtain ⟨idx, hidx_range, hc_in_idx⟩ := htransfer
            simp only [List.mem_range] at hidx_range
            simp only [List.mem_append, List.mem_singleton] at hc_in_idx
            rcases hc_in_idx with hc1 | hjclauses
            · -- c1: [Literal.neg xi1, Literal.pos (getCV (idx+1) 0)]
              subst hc1
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at hlit
              rcases hlit with hlit_neg | hlit_pos
              · subst hlit_neg
                simp only [Literal.var, Literal.neg] at hvar
                have hidx1 : idx + 1 < vars.toArray.size := by simp; omega
                rw [← hvar]
                rw [getElem!_pos vars.toArray (idx + 1) hidx1]
                exact hmem_transfer (idx + 1) hidx1
              · subst hlit_pos
                simp only [Literal.var, Literal.pos] at hvar
                rcases hcv_aux_or_vars0 (idx + 1) 0 with ⟨aidx, haux⟩ | ⟨hrow0, _, _⟩
                · rw [haux] at hvar; cases hvar
                · omega
            · -- jClauses
              simp only [List.mem_flatMap] at hjclauses
              obtain ⟨jval, hjval_range, hc_in_j⟩ := hjclauses
              simp only [List.mem_range] at hjval_range
              simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hc_in_j
              let getCV := getCounterVarAux n vars.toArray k auxOffset
              let xi1 := vars.toArray[idx + 1]!
              have hcv_edge_vars0 : ∀ row col, (∃ i' j' h', getCV row col = .edge i' j' h') →
                  getCV row col ∈ vars := by
                intro row col ⟨i', j', h', heq⟩
                simp only [getCV] at heq ⊢
                rcases hcv_aux_or_vars0 row col with ⟨aidx, haux⟩ | ⟨hrow0, hcol0, hvars0⟩
                · rw [haux] at heq; cases heq
                · rw [hvars0]
                  have h0 : 0 < vars.toArray.size := hsize
                  rw [getElem!_pos vars.toArray 0 h0]
                  exact hmem_transfer 0 h0
              have hidx1 : idx + 1 < vars.toArray.size := by simp; omega
              have hxi1_mem : xi1 ∈ vars := by
                simp only [xi1, getElem!_pos vars.toArray (idx + 1) hidx1]
                exact hmem_transfer (idx + 1) hidx1
              have hcv_edge_mem : ∀ r c, getCV r c = PropVar.edge i j h → PropVar.edge i j h ∈ vars := by
                intro r c heq
                have hmem := hcv_edge_vars0 r c ⟨i, j, h, heq⟩
                rw [heq] at hmem; exact hmem
              have hxi1_edge_mem : xi1 = PropVar.edge i j h → PropVar.edge i j h ∈ vars := by
                intro heq; rw [← heq]; exact hxi1_mem
              have close_goal : ∀ x, lit = Literal.pos x ∨ lit = Literal.neg x →
                  (x = xi1 ∨ ∃ r c, x = getCV r c) → PropVar.edge i j h ∈ vars := by
                intro x hliteq hxkind
                rcases hliteq with heq | heq <;>
                  (subst heq; simp only [Literal.var, Literal.pos, Literal.neg] at hvar)
                all_goals rcases hxkind with hxi | ⟨r, c, hrc⟩
                all_goals (first | (subst hxi; exact hxi1_edge_mem hvar)
                                 | (subst hrc; exact hcv_edge_mem _ _ hvar))
              by_cases hjlt : jval < k - 1
              · simp only [hjlt, ↓reduceIte, List.mem_cons, List.mem_nil_iff, or_false] at hc_in_j
                rcases hc_in_j with (hceq | hceq) | (hceq | hceq) <;>
                  (subst hceq; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hlit)
                · rcases hlit with h | h
                  · exact close_goal _ (Or.inr h) (Or.inr ⟨_, _, rfl⟩)
                  · exact close_goal _ (Or.inl h) (Or.inr ⟨_, _, rfl⟩)
                · rcases hlit with h | h | h
                  · exact close_goal _ (Or.inl h) (Or.inr ⟨_, _, rfl⟩)
                  · exact close_goal _ (Or.inl h) (Or.inl rfl)
                  · exact close_goal _ (Or.inr h) (Or.inr ⟨_, _, rfl⟩)
                · rcases hlit with h | h | h
                  · exact close_goal _ (Or.inr h) (Or.inr ⟨_, _, rfl⟩)
                  · exact close_goal _ (Or.inr h) (Or.inl rfl)
                  · exact close_goal _ (Or.inl h) (Or.inr ⟨_, _, rfl⟩)
                · rcases hlit with h | h
                  · exact close_goal _ (Or.inl h) (Or.inr ⟨_, _, rfl⟩)
                  · exact close_goal _ (Or.inr h) (Or.inr ⟨_, _, rfl⟩)
              · simp only [hjlt, ↓reduceIte, List.not_mem_nil, or_false] at hc_in_j
                rcases hc_in_j with hceq | hceq <;>
                  (subst hceq; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hlit)
                · rcases hlit with h | h
                  · exact close_goal _ (Or.inr h) (Or.inr ⟨_, _, rfl⟩)
                  · exact close_goal _ (Or.inl h) (Or.inr ⟨_, _, rfl⟩)
                · rcases hlit with h | h | h
                  · exact close_goal _ (Or.inl h) (Or.inr ⟨_, _, rfl⟩)
                  · exact close_goal _ (Or.inl h) (Or.inl rfl)
                  · exact close_goal _ (Or.inr h) (Or.inr ⟨_, _, rfl⟩)
        · -- atLeastClause is a single unit clause with aux var
          simp only [List.mem_singleton] at hatLeast
          subst hatLeast
          simp only [List.mem_singleton] at hlit
          subst hlit
          simp only [Literal.var, Literal.pos] at hvar
          cases hvar

/-- Completeness for single min degree vertex: degree bound implies vertex CNF satisfiable -/
theorem encodeMinDegreeVertex_complete (n : Nat) (v : Fin n) (d : Nat)
    (σ : Assignment n) (auxOffset : Nat)
    (hbound : d ≤ (PropGraph.fromAssignment σ).toSimpleGraph.degree v) :
    ∃ σ', (∀ i j h, σ' (.edge i j h) = σ (.edge i j h)) ∧
          CNF.eval σ' (encodeMinDegreeVertex n v d auxOffset).1 = true := by
  unfold encodeMinDegreeVertex
  have hcount : d ≤ ((vertexEdgeVars n v).map σ).countP id := by
    rw [vertexEdgeVars_count_eq_degree]
    exact hbound
  have hvars_edge := vertexEdgeVars_all_edge n v
  obtain ⟨σ', hagree_vars, hsat⟩ := encodeAtLeastK_complete σ (vertexEdgeVars n v) d auxOffset
    hcount hvars_edge
  let σ'' := combineEdgeAux σ σ'
  refine ⟨σ'', ?_, ?_⟩
  · intro i j h
    exact combineEdgeAux_edge σ σ' i j h
  · have hagree : ∀ c ∈ (encodeAtLeastK n (vertexEdgeVars n v) d auxOffset).1,
        ∀ lit ∈ c, σ'' (Literal.var lit) = σ' (Literal.var lit) := by
      intro c hc lit hlit
      match hv : Literal.var lit with
      | .edge i j h =>
        simp only [σ'', combineEdgeAux]
        have hedge_in_vars : PropVar.edge i j h ∈ vertexEdgeVars n v :=
          edge_in_encodeAtLeastK (vertexEdgeVars n v) d auxOffset c hc lit hlit i j h hv
        rw [← hagree_vars (.edge i j h) hedge_in_vars]
      | .aux idx =>
        simp only [σ'', combineEdgeAux]
    rw [CNF.eval_eq_of_agree σ'' σ' _ hagree]
    exact hsat

/-- Completeness for the min degree fold structure -/
lemma encodeMinDegree_fold_complete (n d : Nat) (σ : Assignment n)
    (vs : List (Fin n)) (initOffset : Nat)
    (hbound : ∀ v ∈ vs, d ≤ (PropGraph.fromAssignment σ).toSimpleGraph.degree v) :
    ∃ σ', (∀ i j h, σ' (.edge i j h) = σ (.edge i j h)) ∧
          CNF.eval σ' (encodeMinDegree_fold n d vs [] initOffset).1 = true := by
  induction vs generalizing initOffset with
  | nil => exact ⟨σ, fun _ _ _ => rfl, rfl⟩
  | cons v vs ih =>
    have hv_bound : d ≤ (PropGraph.fromAssignment σ).toSimpleGraph.degree v :=
      hbound v List.mem_cons_self
    obtain ⟨σ_v, hσ_v_edge, hσ_v_sat⟩ := encodeMinDegreeVertex_complete n v d σ initOffset hv_bound
    let newOffset := initOffset + (encodeMinDegreeVertex n v d initOffset).2
    have hvs_bound : ∀ v' ∈ vs, d ≤ (PropGraph.fromAssignment σ).toSimpleGraph.degree v' :=
      fun v' hv' => hbound v' (List.mem_cons_of_mem _ hv')
    obtain ⟨σ_vs, hσ_vs_edge, hσ_vs_sat⟩ := ih newOffset hvs_bound
    let σ_combined := combineAuxAtSplit σ σ_v σ_vs newOffset
    refine ⟨σ_combined, ?_, ?_⟩
    · intro i j h; exact combineAuxAtSplit_edge σ σ_v σ_vs newOffset i j h
    · rw [encodeMinDegree_fold_cons]
      rw [CNF.eval_append, Bool.and_eq_true]
      constructor
      · -- Vertex v's CNF
        have hagree_v : ∀ c ∈ (encodeMinDegreeVertex n v d initOffset).1,
            ∀ lit ∈ c, σ_combined (Literal.var lit) = σ_v (Literal.var lit) := by
          intro c hc lit hlit
          match hv : Literal.var lit with
          | .edge i j h => simp only [σ_combined, combineAuxAtSplit_edge, hσ_v_edge]
          | .aux idx =>
            -- Aux vars for vertex v are in range [initOffset, newOffset)
            simp only [σ_combined]
            have hvars_edge := vertexEdgeVars_all_edge n v
            unfold encodeMinDegreeVertex at hc
            have ⟨_, hidx_lt⟩ := aux_in_encodeAtLeastK (vertexEdgeVars n v) d initOffset
              hvars_edge c hc lit hlit idx hv
            rw [combineAuxAtSplit_aux_lt σ σ_v σ_vs newOffset idx hidx_lt]
        rw [CNF.eval_eq_of_agree σ_combined σ_v _ hagree_v]
        exact hσ_v_sat
      · -- Remaining vertices' CNF
        have hagree_vs : ∀ c ∈ (encodeMinDegree_fold n d vs [] newOffset).1,
            ∀ lit ∈ c, σ_combined (Literal.var lit) = σ_vs (Literal.var lit) := by
          intro c hc lit hlit
          match hv : Literal.var lit with
          | .edge i j h => simp only [σ_combined, combineAuxAtSplit_edge, hσ_vs_edge]
          | .aux idx =>
            -- Aux vars for vs start at newOffset, so idx >= newOffset
            simp only [σ_combined]
            have hidx_ge : idx ≥ newOffset :=
              aux_in_encodeMinDegree_fold' vs newOffset c hc lit hlit idx hv
            rw [combineAuxAtSplit_aux_ge σ σ_v σ_vs newOffset idx hidx_ge]
        rw [CNF.eval_eq_of_agree σ_combined σ_vs _ hagree_vs]
        exact hσ_vs_sat

/-- Completeness for min degree: degree bound implies CNF satisfiable.
    Returns an extended assignment that agrees on edges and satisfies the CNF.
    Note: This proof depends on encodeAtLeastK_complete from SequentialCounterProof.lean -/
theorem encodeMinDegree_complete (n : Nat) (d : Nat) (σ : Assignment n)
    (hbound : ∀ v, d ≤ (PropGraph.fromAssignment σ).toSimpleGraph.degree v) :
    ∃ σ', (∀ i j h, σ' (.edge i j h) = σ (.edge i j h)) ∧
          CNF.eval σ' (encodeMinDegree n d) = true := by
  rw [encodeMinDegree_eq_fold]
  exact encodeMinDegree_fold_complete n d σ (List.finRange n) 0 (fun v _ => hbound v)

/-! ## Minimum Degree Correctness -/

/-- Correctness at satisfiability level: CNF satisfiable iff there exists a graph with min degree ≥ d.
    Forward: any satisfying assignment gives a graph with degree bound.
    Backward: any graph with degree bound can be extended to satisfy the CNF. -/
theorem encodeMinDegree_satisfiable_iff (n : Nat) (d : Nat) :
    (∃ σ : Assignment n, CNF.eval σ (encodeMinDegree n d) = true) ↔
    (∃ σ : Assignment n, ∀ v, d ≤ (PropGraph.fromAssignment σ).toSimpleGraph.degree v) := by
  constructor
  · intro ⟨σ, hsat⟩
    exact ⟨σ, encodeMinDegree_sound n d σ hsat⟩
  · intro ⟨σ, hbound⟩
    obtain ⟨σ', _, hsat⟩ := encodeMinDegree_complete n d σ hbound
    exact ⟨σ', hsat⟩

/-! ## Constraint Semantics Match Encoding -/

/-- The degree constraint encoding is sound: satisfaction implies constraint holds -/
theorem encodeDegreeConstraint_sound (n : Nat) (c : Constraint n) (σ : Assignment n)
    (hsat : CNF.eval σ (encodeDegreeConstraint n c) = true) :
    match c with
    | .minDegree d => ∀ v, d ≤ (PropGraph.fromAssignment σ).toSimpleGraph.degree v
    | .maxDegree d => ∀ v, (PropGraph.fromAssignment σ).toSimpleGraph.degree v ≤ d
    | _ => True := by
  match c with
  | .minDegree d =>
    simp only [encodeDegreeConstraint] at hsat
    exact encodeMinDegree_sound n d σ hsat
  | .maxDegree d =>
    simp only [encodeDegreeConstraint] at hsat
    exact encodeMaxDegree_sound n d σ hsat
  | .triangleFree => trivial
  | .cliqueFree _ => trivial
  | .ckFree _ => trivial
  | .minGirth _ => trivial
  | .minGirthCompact _ => trivial
  | .diameter2 => trivial
  | .diameter2Critical => trivial
  | .nonBipartite => trivial
  | .minEdges _ => trivial

end LeanSMS.Encode
