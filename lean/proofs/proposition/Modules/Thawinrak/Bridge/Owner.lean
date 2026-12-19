import Thawinrak.Bridge.Blocks

/-
Bridge for the Lean4Human preorder-filter target of Thawinrak Problem 6.4, written for this
submission. Owners presented by block assignments.
-/

namespace L4HBridge

open Finset Polynomial Equiv Equiv.Perm ThawinrakCycles ThawinrakRegroup

section Join
variable {L : Type*} {s : L → ℕ} {m : ℕ}

theorem blockPermEquiv_apply' (a : Assignments s m) (p : ∀ l, Perm (Fin (s l))) (l : L)
    (i : Fin (s l)) :
    (blockPermEquiv a p).val (orderedFiber s a l i).val = (orderedFiber s a l (p l i)).val := by
  conv_rhs => rw [← congrArg (fun q => q l i) ((blockPermEquiv a).symm_apply_apply p)]
  simp [blockPermEquiv, Equiv.permCongr_def, subtypePerm_apply]

theorem orderedFiber_strictMono (a : Assignments s m) (l : L) :
    StrictMono fun i : Fin (s l) => (orderedFiber s a l i).val :=
  Subtype.strictMono_coe _ |>.comp (orderedFiber s a l).strictMono

theorem orderedFiber_mem (a : Assignments s m) (l : L) (i : Fin (s l)) :
    a.val (orderedFiber s a l i).val = l :=
  (orderedFiber s a l i).prop

theorem orderedFiber_surj (a : Assignments s m) (y : Fin m) :
    ∃ i : Fin (s (a.val y)), (orderedFiber s a (a.val y) i).val = y :=
  ⟨(orderedFiber s a (a.val y)).symm ⟨y, rfl⟩, by simp⟩

/-- The layout of all blocks, read through the increasing enumerations. -/
noncomputable def layout [DecidableEq L] (a : Assignments s m) : (Σ l, Fin (s l)) ≃ Fin m :=
  (Equiv.sigmaCongrRight (fun l => (orderedFiber s a l).toEquiv)).trans
    (Equiv.sigmaFiberEquiv a.val)

theorem layout_apply [DecidableEq L] (a : Assignments s m) (l : L) (i : Fin (s l)) :
    layout a ⟨l, i⟩ = (orderedFiber s a l i).val := rfl

theorem prod_layout [DecidableEq L] [Fintype L] (a : Assignments s m) (f : Fin m → ℚ[X]) :
    (∏ y, f y) = ∏ l, ∏ i : Fin (s l), f (orderedFiber s a l i).val := by
  rw [← (layout a).prod_comp, Fintype.prod_sigma]
  rfl

end Join

section Owner
variable {n : ℕ} {τ : Fin n → Fin n → Prop} {H : Finset (Fin n)}

def embL : Option (Inside H ⊕ SourceFilter τ) → Option (Blk n) :=
  Option.map (Sum.map Subtype.val Subtype.val)

theorem embL_injective : Function.Injective (embL (τ := τ) (H := H)) :=
  Option.map_injective (Sum.map_injective.2 ⟨Subtype.val_injective, Subtype.val_injective⟩)

theorem embL_eq_inl {l : Option (Inside H ⊕ SourceFilter τ)} {x : Fin n} :
    embL l = some (Sum.inl x) ↔ ∃ h : x ∈ H, l = some (Sum.inl ⟨x, h⟩) := by
  constructor
  · intro h
    rcases l with _ | (y | G)
    · exact absurd h (by simp [embL])
    · have hy : y.val = x := by simpa [embL] using h
      subst hy
      exact ⟨y.prop, rfl⟩
    · exact absurd h (by simp [embL])
  · rintro ⟨_, rfl⟩
    rfl

variable {P : Type} {r : Inside H → ℕ} {k : SourceFilter τ → ℕ} {ell : ℕ}

abbrev Asg (H : Finset (Fin n)) (τ : Fin n → Fin n → Prop) (r : Inside H → ℕ)
    (k : SourceFilter τ → ℕ) (ell n : ℕ) :=
  Assignments (blockSize r k ell) n

def ownerOf (a : Asg H τ r k ell n) : Own n := fun y => embL (a.val y)

theorem card_fiber (a : Asg H τ r k ell n) (l : Option (Inside H ⊕ SourceFilter τ)) :
    (univ.filter fun y => a.val y = l).card = blockSize r k ell l := by
  rw [← a.prop l, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem pSize_ownerOf (a : Asg H τ r k ell n) (x : Fin n) :
    pSize (ownerOf a) x = if h : x ∈ H then r ⟨x, h⟩ + 2 else 0 := by
  classical
  unfold pSize bSize ownerOf
  split_ifs with h
  · refine Eq.trans ?_ (card_fiber a (some (Sum.inl ⟨x, h⟩)))
    congr 1
    ext y
    simp only [mem_filter, mem_univ, true_and, embL_eq_inl]
    constructor
    · rintro ⟨_, hy⟩
      exact hy
    · intro hy
      exact ⟨h, hy⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro y _ hy
    obtain ⟨h', _⟩ := embL_eq_inl.1 hy
    exact h h'

theorem exists_pos (a : Asg H τ r k ell n) (l : Option (Inside H ⊕ SourceFilter τ)) (y : Fin n)
    (hy : a.val y = l) : ∃ i, (orderedFiber _ a l i).val = y := by
  subst hy
  exact orderedFiber_surj a y

theorem owner_ordFib (a : Asg H τ r k ell n) (l : Option (Inside H ⊕ SourceFilter τ))
    (i : Fin (blockSize r k ell l)) : ownerOf a (orderedFiber _ a l i).val = embL l := by
  unfold ownerOf
  rw [orderedFiber_mem]

theorem isLeastL_ordFib (a : Asg H τ r k ell n) (l : Option (Inside H ⊕ SourceFilter τ))
    (i : Fin (blockSize r k ell l)) (x : Fin n) :
    IsLeastL (ownerOf a) x (orderedFiber _ a l i).val ↔
      (∃ h : x ∈ H, l = some (Sum.inl ⟨x, h⟩)) ∧ i.val = 0 := by
  unfold IsLeastL
  rw [owner_ordFib, embL_eq_inl]
  constructor
  · rintro ⟨hl, hmin⟩
    refine ⟨hl, ?_⟩
    have h0 := hmin (orderedFiber _ a l ⟨0, lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩).val
      (by rw [owner_ordFib, embL_eq_inl]; exact hl)
    have := (orderedFiber_strictMono a l).le_iff_le.1 h0
    exact Nat.le_zero.1 (Fin.le_def.1 this)
  · rintro ⟨hl, hi⟩
    refine ⟨hl, fun other ho => ?_⟩
    have hao : a.val other = l := by
      apply embL_injective
      have : embL (a.val other) = some (Sum.inl x) := ho
      rw [this]
      obtain ⟨h, rfl⟩ := hl
      rfl
    obtain ⟨i', hi'⟩ := exists_pos a l other hao
    rw [← hi']
    exact (orderedFiber_strictMono a l).monotone (Fin.le_def.2 (by rw [hi]; exact Nat.zero_le _))

theorem dist_some {o : Own n} {d : Fin n → Option (Fin n)} (hd : DistOK o d) {x y : Fin n}
    (h : d x = some y) : o y = some (Sum.inl x) ∧ ¬ IsLeastL o x y := by
  have := hd x
  rw [h] at this
  exact this

theorem not_reserved (a : Asg H τ r k ell n) {d : Fin n → Option (Fin n)}
    (hd : DistOK (ownerOf a) d) (l : Option (Inside H ⊕ SourceFilter τ))
    (hl : ∀ x, embL l ≠ some (Sum.inl x)) (i : Fin (blockSize r k ell l)) :
    ¬ Reserved (ownerOf a) d (orderedFiber _ a l i).val := by
  rintro ⟨x, hx | hx⟩
  · exact hl x ((owner_ordFib a l i).symm.trans hx.1)
  · exact hl x ((owner_ordFib a l i).symm.trans (dist_some hd hx).1)

theorem reserved_principal (a : Asg H τ r k ell n) {d : Fin n → Option (Fin n)}
    (hd : DistOK (ownerOf a) d) (x : Inside H) :
    ∃ b : Fin (r x + 1), ∀ i : Fin (r x + 2),
      Reserved (ownerOf a) d (orderedFiber _ a (some (Sum.inl x)) i).val ↔ i = 0 ∨ i = b.succ := by
  have hpx : pSize (ownerOf a) x.val ≠ 0 := by
    rw [pSize_ownerOf, dite_eq_left x.prop]
    omega
  have hdx := hd x.val
  rcases hdo : d x.val with _ | y0
  · rw [hdo] at hdx
    exact absurd hdx hpx
  obtain ⟨ho, hnl⟩ := dist_some hd hdo
  have hay : a.val y0 = some (Sum.inl x) := embL_injective ho
  obtain ⟨j0, hj0⟩ : ∃ j0 : Fin (r x + 2),
      (orderedFiber _ a (some (Sum.inl x)) j0).val = y0 := exists_pos a _ y0 hay
  have hj0ne : j0 ≠ 0 := by
    rintro rfl
    rw [← hj0] at hnl
    exact hnl ((isLeastL_ordFib a _ _ x.val).2 ⟨⟨x.prop, rfl⟩, rfl⟩)
  obtain ⟨b, hb⟩ := Fin.exists_succ_eq.2 hj0ne
  refine ⟨b, fun i => ?_⟩
  constructor
  · rintro ⟨x', hx' | hx'⟩
    · left
      exact Fin.ext ((isLeastL_ordFib a (some (Sum.inl x)) i x').1 hx').2
    · right
      have h1 := (dist_some hd hx').1
      rw [owner_ordFib a (some (Sum.inl x)) i] at h1
      have hxx : x' = x.val := by
        simp only [embL, Option.map_some, Sum.map_inl, Option.some.injEq,
          Sum.inl.injEq] at h1
        exact h1.symm
      subst hxx
      rw [hdo, Option.some.injEq, ← hj0] at hx'
      rw [hb]
      exact ((orderedFiber _ a _).injective (Subtype.val_injective hx')).symm
  · rintro (rfl | rfl)
    · exact ⟨x.val, Or.inl ((isLeastL_ordFib a _ _ x.val).2 ⟨⟨x.prop, rfl⟩, rfl⟩)⟩
    · refine ⟨x.val, Or.inr ?_⟩
      rw [hdo, ← hj0, hb]

variable (v : Finset (Fin n) → ℕ)

noncomputable def psiB (a : Asg H τ r k ell n) (d : Fin n → Option (Fin n))
    (l : Option (Inside H ⊕ SourceFilter τ)) (ρ : Perm (Fin (blockSize r k ell l)))
    (i : Fin (blockSize r k ell l)) : ℚ[X] := by
  classical
  exact if IsOrbitMin ρ i ∧ ¬ Reserved (ownerOf a) d (orderedFiber _ a l i).val then
    cycW v (embL l) (orbit ρ i).card else 1

noncomputable def phiB (a : Asg H τ r k ell n) (d : Fin n → Option (Fin n))
    (l : Option (Inside H ⊕ SourceFilter τ)) (ρ : Perm (Fin (blockSize r k ell l))) : ℚ[X] := by
  classical
  exact ∏ i, if (Reserved (ownerOf a) d (orderedFiber _ a l i).val → ρ i = i) then
    psiB v a d l ρ i else 0

noncomputable def localB (r : Inside H → ℕ) (k : SourceFilter τ → ℕ) (ell : ℕ) :
    Option (Inside H ⊕ SourceFilter τ) → ℚ[X]
  | none => ∑ _ρ : Perm (Fin ell), 1
  | some (Sum.inl x) => ∑ ρ : Perm (Fin (r x)), cycleWeight geom (cycleLengths ρ)
  | some (Sum.inr j) =>
    ∑ ρ : Perm (Fin (k j)), cycleWeight (auxiliaryWeight (v j.val)) (cycleLengths ρ)

theorem labelW_ordFib (a : Asg H τ r k ell n) (d : Fin n → Option (Fin n))
    (p : ∀ l, Perm (Fin (blockSize r k ell l))) (l : Option (Inside H ⊕ SourceFilter τ))
    (i : Fin (blockSize r k ell l)) :
    labelW v (ownerOf a) d (blockPermEquiv a p).val (orderedFiber _ a l i).val =
      psiB v a d l (p l) i := by
  classical
  have hint := blockPermEquiv_apply' a p l
  unfold labelW psiB
  refine if_congr ?_ ?_ rfl
  · rw [isCycMin_iff, isOrbitMin_intertwine_iff (orderedFiber_strictMono a l) _ (p l) hint]
  · rw [owner_ordFib, cyc_eq_orbit,
      orbit_card_intertwine (orderedFiber_strictMono a l).injective _ (p l) hint]

open Classical in
theorem step_two (a : Asg H τ r k ell n) (d : Fin n → Option (Fin n))
    (p : ∀ l, Perm (Fin (blockSize r k ell l))) :
    (if PermOK (ownerOf a) d (blockPermEquiv a p).val then
      ∏ y, labelW v (ownerOf a) d (blockPermEquiv a p).val y else 0) =
      ∏ l, phiB v a d l (p l) := by
  have hint := blockPermEquiv_apply' a p
  have hfix : PermOK (ownerOf a) d (blockPermEquiv a p).val ↔
      ∀ l i, Reserved (ownerOf a) d (orderedFiber _ a l i).val → p l i = i := by
    constructor
    · intro h l i hr
      have := (h (orderedFiber _ a l i).val).2 hr
      rw [hint] at this
      exact (orderedFiber _ a l).injective (Subtype.val_injective this)
    · intro h y
      obtain ⟨i, hi⟩ := orderedFiber_surj a y
      refine ⟨congrArg embL ((blockPermEquiv a p).prop y), fun hr => ?_⟩
      rw [← hi] at hr ⊢
      rw [hint, h _ i hr]
  by_cases hc : ∀ l i, Reserved (ownerOf a) d (orderedFiber _ a l i).val → p l i = i
  · rw [itePos (hfix.2 hc), prod_layout a]
    refine prod_congr rfl fun l _ => ?_
    unfold phiB
    refine prod_congr rfl fun i _ => ?_
    rw [itePos (hc l i), labelW_ordFib]
  · rw [iteNeg (mt hfix.1 hc)]
    push Not at hc
    obtain ⟨l, i, hr, hne⟩ := hc
    refine (prod_eq_zero (mem_univ l) ?_).symm
    unfold phiB
    exact prod_eq_zero (mem_univ i) (iteNeg (fun h => hne (h hr)) _ _)

theorem block_sum (a : Asg H τ r k ell n) {d : Fin n → Option (Fin n)}
    (hd : DistOK (ownerOf a) d) (l : Option (Inside H ⊕ SourceFilter τ)) :
    (∑ ρ, phiB v a d l ρ) = localB v r k ell l := by
  classical
  rcases l with _ | (x | j)
  · refine sum_congr rfl fun ρ _ => prod_eq_one fun i _ => ?_
    have hn := not_reserved a hd none (fun x h => by simp [embL] at h) i
    rw [itePos (fun h => absurd h hn)]
    unfold psiB
    split_ifs <;> rfl
  · obtain ⟨b, hb⟩ := reserved_principal a hd x
    refine principal_local b (phiB v a d (some (Sum.inl x))) (psiB v a d (some (Sum.inl x)))
      (fun ρ hρ => ?_) (fun ρ hρ => ?_) (fun ρ i hi => ?_) (fun ρ i hi => ?_)
    · unfold phiB
      refine prod_congr rfl fun i _ => itePos (fun hr => ?_) _ _
      rcases (hb i).1 hr with rfl | rfl
      · exact hρ.1
      · exact hρ.2
    · unfold phiB
      have : ∃ i, (i = 0 ∨ i = b.succ) ∧ ρ i ≠ i := by
        by_contra hcon
        push Not at hcon
        exact hρ ⟨hcon 0 (Or.inl rfl), hcon b.succ (Or.inr rfl)⟩
      obtain ⟨i, hi, hne⟩ := this
      exact prod_eq_zero (mem_univ i) (iteNeg (fun h => hne (h ((hb i).2 hi))) _ _)
    · unfold psiB
      have hr : ¬ Reserved (ownerOf a) d (orderedFiber _ a (some (Sum.inl x)) i).val := by
        rw [hb i]
        rintro (h | h)
        · exact hi.2.1 h
        · exact hi.2.2 h
      rw [itePos ⟨hi.1, hr⟩]
      rfl
    · unfold psiB
      refine iteNeg (fun h => hi ⟨h.1, ?_⟩) _ _
      have := h.2
      rw [hb i] at this
      push Not at this
      exact this
  · have hn := not_reserved a hd (some (Sum.inr j)) (fun x h => by simp [embL] at h)
    refine sum_congr rfl fun ρ _ => ?_
    unfold phiB
    rw [prod_congr rfl fun i _ => itePos (fun h => absurd h (hn i)) _ _]
    refine prod_eq_cycleWeight ρ _ _ (fun i hi => ?_) (fun i hi => ?_)
    · unfold psiB
      rw [itePos ⟨hi, hn i⟩]
      rfl
    · unfold psiB
      exact iteNeg (fun h => hi h.1) _ _

open Classical in
theorem perm_sum (a : Asg H τ r k ell n) {d : Fin n → Option (Fin n)}
    (hd : DistOK (ownerOf a) d) :
    (∑ π : Perm (Fin n), if PermOK (ownerOf a) d π then
      ∏ y, labelW v (ownerOf a) d π y else 0) = ∏ l, localB v r k ell l := by
  have h1 : ∀ π : Perm (Fin n), PermOK (ownerOf a) d π → ∀ y, a.val (π y) = a.val y :=
    fun π h y => embL_injective (h y).1
  rw [← Fintype.sum_subtype_add_sum_subtype (fun π : Perm (Fin n) => ∀ y, a.val (π y) = a.val y)]
  have key : ∀ π : {π : Perm (Fin n) // ¬ ∀ y, a.val (π y) = a.val y},
      (if PermOK (ownerOf a) d π.val then ∏ y, labelW v (ownerOf a) d π.val y else 0) = 0 :=
    fun π => iteNeg (fun h => π.prop (h1 π.val h)) _ _
  rw [Fintype.sum_congr _ _ key, sum_const_zero, add_zero]
  rw [← (blockPermEquiv a).sum_comp]
  rw [sum_congr rfl fun p _ => step_two v a d p]
  rw [← Fintype.prod_sum (fun l ρ => phiB v a d l ρ)]
  exact prod_congr rfl fun l _ => block_sum v a hd l

end Owner

end L4HBridge
