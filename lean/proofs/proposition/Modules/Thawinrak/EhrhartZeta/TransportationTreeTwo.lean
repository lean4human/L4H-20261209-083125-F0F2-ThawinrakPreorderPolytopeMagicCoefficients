import Thawinrak.EhrhartZeta.TransportationTree

/-
Adapted from TrureTuring, the-omega-institute/trureturing at commit
696f29eed956d53552c75b5eaf38af31f3bad616, file D5/S3/Combinatorics/Poset/EhrhartZeta/TransportationTree.lean,
licensed under the Apache License, Version 2.0. Formalizes results of Warut Thawinrak,
Preorder-Filter Polytopes (arXiv:2612.13314v1). Changes: this module is the second part of that
file, after minimum_isTree; it reopens the namespace and variables of the first part
(Thawinrak.EhrhartZeta.TransportationTree), and option-setting lines were removed.
-/


open scoped BigOperators Classical

namespace MatrixTransportation

variable {L R : Type*} {r : L → R → Prop}

variable [Fintype L] [Fintype R]

/-- The left and right vertices reachable from the left endpoint after deleting an edge. -/
noncomputable def leftCut (G : SimpleGraph (L ⊕ R)) (e : Edge r) : Finset L :=
  Finset.univ.filter fun u => (G.deleteEdges {e.key}).Reachable e.left (.inl u)

noncomputable def rightCut (G : SimpleGraph (L ⊕ R)) (e : Edge r) : Finset R :=
  Finset.univ.filter fun v => (G.deleteEdges {e.key}).Reachable e.left (.inr v)

/-- The flow on a forest edge is exactly the excess on the cut at its left endpoint. -/
theorem forest_edge_eq_cut {P : Edge r → Prop} (hG : (graph P).IsAcyclic)
    {f : Flow r} (hf : ∀ e, ¬ P e → f e = 0) {e : Edge r} (he : P e) :
    f e = (∑ u ∈ leftCut (graph P) e, row f u)
      - (∑ v ∈ rightCut (graph P) e, col f v) := by
  let G := graph P
  let H := G.deleteEdges {e.key}
  let U := leftCut G e
  let V := rightCut G e
  have hU (u : L) : u ∈ U ↔ H.Reachable e.left (.inl u) := by simp [U, H, leftCut]
  have hV (v : R) : v ∈ V ↔ H.Reachable e.left (.inr v) := by simp [V, H, rightCut]
  have hleft : e.val.1 ∈ U := (hU _).mpr SimpleGraph.Reachable.rfl
  have hright : e.val.2 ∉ V := by
    intro h
    have abridge := (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hG)
      ((graph_adj_edge P e).mpr he)
    exact (SimpleGraph.isBridge_iff.mp abridge) ((hV _).mp h)
  change f e = (∑ u ∈ U, row f u) - ∑ v ∈ V, col f v
  rw [cut_balance, Finset.sum_eq_single e _ (by simp)]
  · simp [hleft, hright]
  · intro d _ hde
    by_cases hd : P d
    · have hadj : H.Adj d.left d.right := SimpleGraph.deleteEdges_adj.mpr
        ⟨(graph_adj_edge P d).mpr hd,
          fun hdkey => hde (Edge.key_injective (Set.mem_singleton_iff.mp hdkey))⟩
      have hreach : H.Reachable e.left d.left ↔ H.Reachable e.left d.right :=
        ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩
      have hmem : d.val.1 ∈ U ↔ d.val.2 ∈ V :=
        (hU _).trans (hreach.trans (hV _).symm)
      rw [if_congr hmem rfl rfl, sub_self, zero_mul]
    · simp [hf d hd]

theorem eq_zero_of_forest_balance {P : Edge r → Prop} (hG : (graph P).IsAcyclic)
    {f : Flow r} (hf : ∀ e, ¬ P e → f e = 0) (hb : ∀ v, balance f v = 0) : f = 0 := by
  funext e
  by_cases he : P e
  · rw [forest_edge_eq_cut hG hf he]
    simp [row, col, hb]
  · exact hf e he

/-- Congruent margins imply congruent edge values for flows carried by the same forest. -/
theorem forest_flow_sub_dvd {P : Edge r → Prop} (hG : (graph P).IsAcyclic)
    {f g : Flow r} (hf : ∀ e, ¬ P e → f e = 0) (hg : ∀ e, ¬ P e → g e = 0)
    {M : ℤ} (hr : ∀ u, M ∣ row f u - row g u) (hc : ∀ v, M ∣ col f v - col g v)
    (e : Edge r) : M ∣ f e - g e := by
  by_cases he : P e
  · have hsub (d : Edge r) (hd : ¬ P d) : (f - g) d = 0 := by
      simp [hf d hd, hg d hd]
    change M ∣ (f - g) e
    rw [forest_edge_eq_cut hG hsub he]
    apply dvd_sub
    · exact Finset.dvd_sum fun u _ => by simpa [row, balance_sub] using hr u
    · refine Finset.dvd_sum fun v _ => ?_
      have hcol : col (f - g) v = col f v - col g v := by
        simp only [col, balance_sub]
        omega
      rw [hcol]
      exact hc v
  · simp [hf e he, hg e he]

private noncomputable def returnPath {P : Edge r → Prop} (hT : (graph P).IsTree)
    (e : Edge r) : (graph P).Path e.right e.left :=
  ⟨(hT.connected.exists_isPath e.right e.left).choose,
    (hT.connected.exists_isPath e.right e.left).choose_spec⟩

/-- The vector of the fundamental cycle for an outside edge, oriented positively at that edge. -/
noncomputable def fundamentalCycle {P : Edge r → Prop} (hT : (graph P).IsTree)
    (e : Edge r) : Flow r :=
  step e.left e.right + walkFlow (returnPath hT e).val

theorem fundamentalCycle_balance {P : Edge r → Prop} (hT : (graph P).IsTree)
    (e : Edge r) (v : L ⊕ R) : balance (fundamentalCycle hT e) v = 0 := by
  have he : (graph fun _ : Edge r => True).Adj e.left e.right :=
    (graph_adj_edge _ e).mpr trivial
  unfold fundamentalCycle
  rw [balance_add, balance_step he,
    balance_walkFlow (r := r) (G := graph P) (graph_mono fun _ _ => trivial)]
  omega

omit [Fintype L] [Fintype R] in
theorem fundamentalCycle_at_outside {P : Edge r → Prop} (hT : (graph P).IsTree)
    (e d : Edge r) (hd : ¬ P d) : fundamentalCycle hT e d = if d = e then 1 else 0 := by
  have hn : d.key ∉ (returnPath hT e).val.edges := by
    intro h
    exact hd ((graph_adj_edge P d).mp
      ((SimpleGraph.mem_edgeSet _).mp ((returnPath hT e).val.edges_subset_edgeSet h)))
  rw [fundamentalCycle, Pi.add_apply, walkFlow_eq_zero_of_notMem _ _ hn, add_zero]
  by_cases h : d = e
  · subst d
    simp [step]
  · have hstep : step e.left e.right d = 0 :=
      not_not.mp ((step_ne_zero_iff _ _ _).not.mpr (fun hk => h (Edge.key_injective hk)))
    simp [hstep, h]

omit [Fintype L] [Fintype R] in
theorem fundamentalCycle_bounds {P : Edge r → Prop} (hT : (graph P).IsTree)
    {e : Edge r} (he : ¬ P e) (d : Edge r) :
    -1 ≤ fundamentalCycle hT e d ∧ fundamentalCycle hT e d ≤ 1 := by
  by_cases hd : d = e
  · subst d
    simp [fundamentalCycle_at_outside hT _ _ he]
  · have hstep : step e.left e.right d = 0 :=
      not_not.mp ((step_ne_zero_iff _ _ _).not.mpr (fun hk => hd (Edge.key_injective hk)))
    simpa [fundamentalCycle, hstep] using
      walkFlow_bounds (returnPath hT e).val (returnPath hT e).property.isTrail d

/-- The fundamental-cycle test uses only the tree and the ordering of allowed edges. -/
def PassesCycleTest [LinearOrder (Edge r)] {P : Edge r → Prop} (hT : (graph P).IsTree) : Prop :=
  ∀ e, ¬ P e → LexLT 0 (fundamentalCycle hT e)

private theorem feasible_add_of_balance {a : L → ℤ} {b : R → ℤ} {f δ : Flow r}
    (hf : Feasible a b f) (hδ : ∀ v, balance δ v = 0)
    (hn : ∀ e, 0 ≤ f e + δ e) : Feasible a b (f + δ) := by
  refine ⟨hn, fun u => ?_, fun v => ?_⟩
  · simpa [row, balance_add, hδ] using hf.2.1 u
  · simpa [col, balance_add, hδ] using hf.2.2 v

omit [Fintype L] [Fintype R] in
private theorem lex_pos_add [LinearOrder (Edge r)] {f g : Flow r}
    (hf : LexLT 0 f) (hg : LexLT 0 g) : LexLT 0 (f + g) := by
  obtain ⟨i, hi, hip⟩ := hf
  obtain ⟨j, hj, hjp⟩ := hg
  change ∀ d < i, (0 : ℤ) = f d at hi
  change ∀ d < j, (0 : ℤ) = g d at hj
  rcases lt_trichotomy i j with hij | rfl | hji
  · refine ⟨i, fun d hd => ?_, ?_⟩
    · change 0 = f d + g d
      rw [← hi d hd, ← hj d (hd.trans hij)]
      simp
    · change 0 < f i + g i
      simpa [← hj i hij] using hip
  · refine ⟨i, fun d hd => ?_, ?_⟩
    · change 0 = f d + g d
      rw [← hi d hd, ← hj d hd]
      simp
    · exact add_pos hip hjp
  · refine ⟨j, fun d hd => ?_, ?_⟩
    · change 0 = f d + g d
      rw [← hi d (hd.trans hji), ← hj d hd]
      simp
    · change 0 < f j + g j
      simpa [← hi j hji] using hjp

omit [Fintype L] [Fintype R] in
private theorem lex_pos_sum [LinearOrder (Edge r)] {I : Type*} (S : Finset I) (hS : S.Nonempty)
    (z : I → Flow r) (hz : ∀ i ∈ S, LexLT 0 (z i)) : LexLT 0 (∑ i ∈ S, z i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact hS.ne_empty rfl |>.elim
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    have hzi := hz i (Finset.mem_insert_self _ _)
    by_cases hs : S.Nonempty
    · exact lex_pos_add hzi (ih hs (fun j hj => hz j (Finset.mem_insert_of_mem hj)))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty, add_zero]
      exact hzi

omit [Fintype L] [Fintype R] in
private theorem lex_pos_smul [LinearOrder (Edge r)] {k : ℤ} {δ : Flow r}
    (hk : 0 < k) (h : LexLT 0 δ) : LexLT 0 (k • δ) := by
  obtain ⟨e, he, hpos⟩ := h
  refine ⟨e, fun d hd => ?_, mul_pos hk hpos⟩
  change 0 = k * δ d
  have hz : δ d = 0 := (he d hd).symm
  simp [hz]

theorem balance_sum {I : Type*} (S : Finset I) (z : I → Flow r) (v : L ⊕ R) :
    balance (∑ i ∈ S, z i) v = ∑ i ∈ S, balance (z i) v := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [balance]
  | @insert i S hi ih => simp [Finset.sum_insert hi, balance_add, ih]

/-- A feasible flow with this positive tree support is lexicographically minimal
exactly when the tree passes the fundamental-cycle test. -/
theorem minimum_iff_cycleTest [LinearOrder (Edge r)] {P : Edge r → Prop}
    (hT : (graph P).IsTree) {a : L → ℤ} {b : R → ℤ} {f : Flow r}
    (hf : Feasible a b f) (hs : support f = graph P) :
    IsMinimum a b f ↔ PassesCycleTest hT := by
  have hs' (e : Edge r) : P e ↔ 0 < f e := by
    rw [← graph_adj_edge P e, ← hs, support_adj_edge]
  have hzero (e : Edge r) (he : ¬ P e) : f e = 0 :=
    le_antisymm (not_lt.mp (he ∘ (hs' e).mpr)) (hf.1 e)
  constructor
  · intro hmin e he
    let δ := fundamentalCycle hT e
    have hδ (v : L ⊕ R) : balance δ v = 0 := fundamentalCycle_balance hT e v
    have hδne : δ ≠ 0 := by
      intro hh
      have := congrFun hh e
      simp [δ, fundamentalCycle_at_outside hT _ _ he] at this
    change toLex (0 : Flow r) < toLex δ
    by_contra! hbad
    have hneg : toLex δ < toLex (0 : Flow r) := by
      refine lt_of_le_of_ne (le_of_not_gt hbad) ?_
      exact fun h => hδne (toLex.injective h)
    have hbetter : LexLT (f + δ) f := by
      obtain ⟨d, hfirst, hlt⟩ := hneg
      refine ⟨d, fun j hj => ?_, ?_⟩
      · change f j + δ j = f j
        have hz : δ j = 0 := hfirst j hj
        rw [hz, add_zero]
      · change f d + δ d < f d
        exact add_lt_of_neg_right _ hlt
    refine hmin.2 _ (feasible_add_of_balance hf hδ ?_) hbetter
    intro d
    by_cases hd : P d
    · have hfpos := (hs' d).mp hd
      have hbound := (fundamentalCycle_bounds hT he d).1
      change -1 ≤ δ d at hbound
      omega
    · have hv := fundamentalCycle_at_outside hT e d hd
      change δ d = _ at hv
      rw [hv, hzero d hd]
      split <;> decide
  · intro htest
    refine ⟨hf, fun g hg hlt => ?_⟩
    let S := Finset.univ.filter fun e : Edge r => ¬ P e ∧ 0 < g e
    let z : Edge r → Flow r := fun e => g e • fundamentalCycle hT e
    let D : Flow r := ∑ e ∈ S, z e
    have hS (e : Edge r) : e ∈ S ↔ ¬ P e ∧ 0 < g e := by simp [S]
    have hD (v : L ⊕ R) : balance D v = 0 := by
      change balance (∑ e ∈ S, z e) v = 0
      rw [balance_sum]
      refine Finset.sum_eq_zero fun e _ => ?_
      change balance (g e • fundamentalCycle hT e) v = 0
      rw [balance_smul, fundamentalCycle_balance, mul_zero]
    have houtside (d : Edge r) (hd : ¬ P d) : D d = g d := by
      change (∑ e ∈ S, z e) d = _
      rw [Finset.sum_apply]
      by_cases hmem : d ∈ S
      · rw [Finset.sum_eq_single_of_mem d hmem]
        · simp [z, fundamentalCycle_at_outside hT _ _ hd]
        · intro e _ hed
          simp [z, fundamentalCycle_at_outside hT _ _ hd, Ne.symm hed]
      · have hgzero : g d = 0 := by
          have hnot : ¬ 0 < g d := fun h => hmem ((hS d).mpr ⟨hd, h⟩)
          exact le_antisymm (not_lt.mp hnot) (hg.1 d)
        rw [hgzero]
        refine Finset.sum_eq_zero fun e he => ?_
        have hne : d ≠ e := fun heq => hmem (heq.symm ▸ he)
        simp [z, fundamentalCycle_at_outside hT _ _ hd, hne]
    have hresidual : g - f - D = 0 := by
      apply eq_zero_of_forest_balance hT.isAcyclic
      · intro d hd
        simp [houtside d hd, hzero d hd]
      · intro v
        have hfg : balance g v = balance f v := by
          rcases v with u | v
          · exact (hg.2.1 u).trans (hf.2.1 u).symm
          · simpa [col] using (hg.2.2 v).trans (hf.2.2 v).symm
        simp [balance_sub, hfg, hD]
    have hdiff : g - f = D := sub_eq_zero.mp hresidual
    obtain ⟨i, hi, hil⟩ := hlt
    have hDneg : LexLT D 0 := by
      rw [← hdiff]
      refine ⟨i, fun j hj => ?_, ?_⟩
      · change g j - f j = 0
        exact sub_eq_zero.mpr (hi j hj)
      · exact sub_neg.mpr hil
    by_cases hne : S.Nonempty
    · exact (not_lt_of_gt (show LexLT 0 D from
          lex_pos_sum S hne z fun e he =>
            lex_pos_smul ((hS e).mp he).2 (htest e ((hS e).mp he).1))) hDneg
    · have hDz : D = 0 := by simp [D, Finset.not_nonempty_iff_eq_empty.mp hne]
      exact (lt_irrefl (toLex (0 : Flow r))) (hDz ▸ hDneg)

/-- Restrict a nonnegative matrix whose positive entries follow the relation to indexed edges. -/
theorem feasible_of_matrix {a : L → ℤ} {b : R → ℤ} (f : L → R → ℤ)
    (hn : ∀ u v, 0 ≤ f u v) (hr : ∀ u, ∑ v, f u v = a u)
    (hc : ∀ v, ∑ u, f u v = b v) (hs : ∀ u v, 0 < f u v → r u v) :
    Feasible a b (fun e : Edge r => f e.val.1 e.val.2) := by
  have hz (p : L × R) (hp : ¬ r p.1 p.2) : f p.1 p.2 = 0 :=
    le_antisymm (not_lt.mp (hp ∘ hs _ _)) (hn _ _)
  let S : Finset (L × R) := Finset.univ.filter fun p => r p.1 p.2
  have hS (p : L × R) : p ∈ S ↔ r p.1 p.2 := by simp [S]
  refine ⟨fun e => hn _ _, fun u => ?_, fun v => ?_⟩
  · let w : L × R → ℤ := fun p => if u = p.1 then f p.1 p.2 else 0
    rw [row_eq_sum, ← Finset.sum_subtype S hS w]
    have hcompl : ∀ p ∈ Finset.univ, ¬ r p.1 p.2 → w p = 0 := by
      intro p _ hp
      simp [w, hz p hp]
    rw [show (∑ p ∈ S, w p) = ∑ p, w p from
      Finset.sum_subset (Finset.subset_univ S) fun p hp hn' => hcompl p hp ((hS p).not.mp hn')]
    rw [Fintype.sum_prod_type_right' (fun x y => w (x, y))]
    simpa [w, Finset.sum_ite_eq] using hr u
  · let w : L × R → ℤ := fun p => if v = p.2 then f p.1 p.2 else 0
    rw [col_eq_sum, ← Finset.sum_subtype S hS w]
    have hcompl : ∀ p ∈ Finset.univ, ¬ r p.1 p.2 → w p = 0 := by
      intro p _ hp
      simp [w, hz p hp]
    rw [show (∑ p ∈ S, w p) = ∑ p, w p from
      Finset.sum_subset (Finset.subset_univ S) fun p hp hn' => hcompl p hp ((hS p).not.mp hn')]
    rw [Fintype.sum_prod_type]
    simpa [w, Finset.sum_ite_eq] using hc v

end MatrixTransportation
