import Thawinrak.Bridge.Hall

/-
Bridge for the Lean4Human preorder-filter target of Thawinrak Problem 6.4, written for this
submission. Owners with fixed principal rows and block sizes are the block assignments.
-/

namespace L4HBridge

open Finset Polynomial Equiv Equiv.Perm ThawinrakCycles ThawinrakRegroup

section Reindex
variable {n : ℕ} {τ : Fin n → Fin n → Prop}

def OwnerOK (τ : Fin n → Fin n → Prop) (o : Own n) : Prop :=
  HallAd τ o ∧ ∀ J, ¬ IsFilterT τ J → bSize o (Sum.inr J) = 0

noncomputable def hOf (o : Own n) : Finset (Fin n) := by
  classical
  exact univ.filter fun x => 0 < pSize o x

theorem mem_hOf (o : Own n) (x : Fin n) : x ∈ hOf o ↔ 0 < pSize o x := by
  classical
  simp [hOf]

abbrev Bnd (H : Finset (Fin n)) : ℕ := Fintype.card (Outside H)

noncomputable def kOf (H : Finset (Fin n)) (o : Own n) : Grid (Inside H ⊕ SourceFilter τ) (Bnd H) :=
  Sum.elim (fun i => ⟨min (pSize o i.val - 1) (Bnd H), Nat.lt_succ_of_le (min_le_right _ _)⟩)
    (fun F => ⟨min (bSize o (Sum.inr F.val)) (Bnd H), Nat.lt_succ_of_le (min_le_right _ _)⟩)

def Cond (τ : Fin n → Fin n → Prop) (H : Finset (Fin n))
    (k : Grid (Inside H ⊕ SourceFilter τ) (Bnd H)) (o : Own n) : Prop :=
  OwnerOK τ o ∧ (∀ x, pSize o x ≠ 1) ∧ hOf o = H ∧ kOf H o = k

abbrev rk {H : Finset (Fin n)} (k : Grid (Inside H ⊕ SourceFilter τ) (Bnd H)) :
    Inside H → ℕ := fun i => (k (.inl i) : ℕ) - 1

abbrev kk {H : Finset (Fin n)} (k : Grid (Inside H ⊕ SourceFilter τ) (Bnd H)) :
    SourceFilter τ → ℕ := fun j => (k (.inr j) : ℕ)

noncomputable abbrev ek {H : Finset (Fin n)} (k : Grid (Inside H ⊕ SourceFilter τ) (Bnd H)) : ℕ :=
  unusedSize (values k)

theorem card_outside (H : Finset (Fin n)) :
    (univ.filter fun y : Fin n => y ∉ H).card = Bnd H := by
  rw [Bnd, Fintype.card_subtype]

open Classical in
theorem bound_of_hall {o : Own n} (h : HallAd τ o) (b : Blk n) :
    demandB o b ≤ Bnd (hOf o) := by
  have := h {b}
  rw [sum_singleton] at this
  refine this.trans ((card_le_card fun y => ?_).trans (card_outside (hOf o)).le)
  simp only [mem_filter, mem_univ, true_and, mem_hOf]
  rintro ⟨hy, _⟩
  omega

theorem sum_card_fibers {L : Type*} [Fintype L] [DecidableEq L] (f : Fin n → L) :
    (∑ l, (univ.filter fun y => f y = l).card) = n := by
  rw [← card_eq_sum_card_fiberwise (fun _ _ => mem_univ _), card_univ, Fintype.card_fin]

open Classical in
noncomputable def backF (H : Finset (Fin n)) (o : Own n) (y : Fin n) :
    Option (Inside H ⊕ SourceFilter τ) :=
  match o y with
  | none => none
  | some (Sum.inl x) => if h : x ∈ H then some (Sum.inl ⟨x, h⟩) else none
  | some (Sum.inr J) =>
    if h : IsFilterT τ J then some (Sum.inr ⟨J, (isFilterT_iff J).1 h⟩) else none

theorem block_pos {o : Own n} {y : Fin n} {b : Blk n} (hy : o y = some b) : 0 < bSize o b := by
  classical
  unfold bSize
  exact card_pos.2 ⟨y, by simp [hy]⟩

theorem embL_backF {H : Finset (Fin n)} {o : Own n} (hO : OwnerOK τ o) (hH : hOf o = H)
    (y : Fin n) : embL (backF (τ := τ) H o y) = o y := by
  classical
  unfold backF
  rcases hy : o y with _ | (x | J)
  · rfl
  · have hx : x ∈ H := by
      rw [← hH, mem_hOf]
      exact block_pos hy
    simp only [hx, dite_true]
    rfl
  · have hJ : IsFilterT τ J := by
      by_contra hJ
      have := block_pos hy
      rw [hO.2 J hJ] at this
      exact lt_irrefl 0 this
    simp only [hJ, dite_true]
    rfl

theorem kOf_inl {H : Finset (Fin n)} {o : Own n} (hO : OwnerOK τ o) (hH : hOf o = H)
    (i : Inside H) : ((kOf (τ := τ) H o (.inl i)) : ℕ) = pSize o i.val - 1 := by
  have := bound_of_hall hO.1 (Sum.inl i.val)
  rw [hH] at this
  exact min_eq_left this

theorem kOf_inr {H : Finset (Fin n)} {o : Own n} (hO : OwnerOK τ o) (hH : hOf o = H)
    (F : SourceFilter τ) : ((kOf (τ := τ) H o (.inr F)) : ℕ) = bSize o (Sum.inr F.val) := by
  have := bound_of_hall hO.1 (Sum.inr F.val)
  rw [hH] at this
  exact min_eq_left this

theorem pSize_ge_two {H : Finset (Fin n)} {k : Grid (Inside H ⊕ SourceFilter τ) (Bnd H)}
    {o : Own n} (hc : Cond τ H k o) (i : Inside H) : 2 ≤ pSize o i.val := by
  have h1 := hc.2.1 i.val
  have h2 : 0 < pSize o i.val := by
    rw [← mem_hOf, hc.2.2.1]
    exact i.prop
  omega

open Classical in
theorem card_backF_eq {H : Finset (Fin n)} {o : Own n} (hO : OwnerOK τ o) (hH : hOf o = H)
    (l : Option (Inside H ⊕ SourceFilter τ)) :
    (univ.filter fun y => backF (τ := τ) H o y = l).card =
      (univ.filter fun y => o y = embL l).card := by
  congr 1
  ext y
  simp only [mem_filter, mem_univ, true_and]
  rw [← embL_backF hO hH y]
  exact embL_injective.eq_iff.symm

open Classical in
theorem card_backF_some {H : Finset (Fin n)} {k : Grid (Inside H ⊕ SourceFilter τ) (Bnd H)}
    {o : Own n} (hc : Cond τ H k o) (l : Inside H ⊕ SourceFilter τ) :
    (univ.filter fun y => backF (τ := τ) H o y = some l).card =
      blockSize (rk k) (kk k) (ek k) (some l) := by
  rw [card_backF_eq hc.1 hc.2.2.1]
  rcases l with i | F
  · show pSize o i.val = (k (.inl i) : ℕ) - 1 + 2
    rw [← hc.2.2.2, kOf_inl hc.1 hc.2.2.1]
    have := pSize_ge_two hc i
    omega
  · show bSize o (Sum.inr F.val) = (k (.inr F) : ℕ)
    rw [← hc.2.2.2, kOf_inr hc.1 hc.2.2.1]

open Classical in
theorem card_backF {H : Finset (Fin n)} {k : Grid (Inside H ⊕ SourceFilter τ) (Bnd H)}
    {o : Own n} (hc : Cond τ H k o) (l : Option (Inside H ⊕ SourceFilter τ)) :
    (univ.filter fun y => backF (τ := τ) H o y = l).card =
      blockSize (rk k) (kk k) (ek k) l := by
  rcases l with _ | l
  · have htot := sum_card_fibers (backF (τ := τ) H o)
    rw [Fintype.sum_option, Fintype.sum_sum_type] at htot
    simp only [card_backF_some hc] at htot
    show _ = Fintype.card (Fin n) - anchoredSize (values k)
    rw [Fintype.card_fin, anchoredSize]
    have hpos : ∀ i : Inside H, 1 ≤ (k (.inl i) : ℕ) := by
      intro i
      have := pSize_ge_two hc i
      rw [← hc.2.2.2, kOf_inl hc.1 hc.2.2.1]
      omega
    have e1 : (∑ i : Inside H, blockSize (rk k) (kk k) (ek k) (some (.inl i))) =
        ∑ i : Inside H, (values k (.inl i) + 1) := by
      refine sum_congr rfl fun i _ => ?_
      show (k (.inl i) : ℕ) - 1 + 2 = (k (.inl i) : ℕ) + 1
      have := hpos i
      omega
    have e2 : (∑ j : SourceFilter τ, blockSize (rk k) (kk k) (ek k) (some (.inr j))) =
        ∑ j : SourceFilter τ, values k (.inr j) := rfl
    rw [e1, e2] at htot
    omega
  · exact card_backF_some hc l

/-- The block assignment of an owner with the given rows and sizes. -/
noncomputable def backA {H : Finset (Fin n)} {k : Grid (Inside H ⊕ SourceFilter τ) (Bnd H)}
    {o : Own n} (hc : Cond τ H k o) : Asg H τ (rk k) (kk k) (ek k) n := by
  classical
  exact ⟨backF H o, fun l => by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact card_backF hc l⟩

theorem ownerOf_backA {H : Finset (Fin n)} {k : Grid (Inside H ⊕ SourceFilter τ) (Bnd H)}
    {o : Own n} (hc : Cond τ H k o) : ownerOf (backA hc) = o :=
  funext fun y => embL_backF hc.1 hc.2.2.1 y

theorem elim_eq_values {H : Finset (Fin n)} {k : Grid (Inside H ⊕ SourceFilter τ) (Bnd H)}
    (hp : Positive (values k)) :
    Sum.elim (fun i => rk k i + 1) (kk k) = values k := by
  funext l
  rcases l with i | j
  · have := hp i
    simp only [values] at this
    show (k (.inl i) : ℕ) - 1 + 1 = (k (.inl i) : ℕ)
    omega
  · rfl

theorem feas_of_cond {H : Finset (Fin n)} {k : Grid (Inside H ⊕ SourceFilter τ) (Bnd H)}
    {o : Own n} (hc : Cond τ H k o) :
    DemandHall (residual (filterRows τ) H) (values k) ∧ Positive (values k) := by
  have hp : Positive (values k) := by
    intro i
    have := pSize_ge_two hc i
    show 0 < (k (.inl i) : ℕ)
    rw [← hc.2.2.2, kOf_inl hc.1 hc.2.2.1]
    omega
  refine ⟨?_, hp⟩
  have hh := hc.1.1
  rw [← ownerOf_backA hc, hall_iff] at hh
  rwa [elim_eq_values hp] at hh

theorem cond_ownerOf {H : Finset (Fin n)} {k : Grid (Inside H ⊕ SourceFilter τ) (Bnd H)}
    (hf : DemandHall (residual (filterRows τ) H) (values k) ∧ Positive (values k))
    (a : Asg H τ (rk k) (kk k) (ek k) n) : Cond τ H k (ownerOf a) := by
  have hO : OwnerOK τ (ownerOf a) := by
    refine ⟨?_, fun J hJ => ?_⟩
    · rw [hall_iff, elim_eq_values hf.2]
      exact hf.1
    · rw [bSize_ownerOf, dite_eq_right hJ]
  have hH : hOf (ownerOf a) = H := by
    ext x
    rw [mem_hOf, pSize_ownerOf]
    split_ifs with h <;> simp [h]
  refine ⟨hO, fun x => ?_, hH, ?_⟩
  · rw [pSize_ownerOf]
    split_ifs <;> omega
  · funext l
    apply Fin.ext
    rcases l with i | F
    · rw [kOf_inl hO hH, pSize_ownerOf, dite_eq_left i.prop]
      have := hf.2 i
      simp only [values] at this
      show (k (.inl i) : ℕ) - 1 + 2 - 1 = (k (.inl i) : ℕ)
      omega
    · rw [kOf_inr hO hH, bSize_ownerOf, dite_eq_left ((isFilterT_iff _).2 F.prop)]

theorem backA_ownerOf {H : Finset (Fin n)} {k : Grid (Inside H ⊕ SourceFilter τ) (Bnd H)}
    (hf : DemandHall (residual (filterRows τ) H) (values k) ∧ Positive (values k))
    (a : Asg H τ (rk k) (kk k) (ek k) n) : backA (cond_ownerOf hf a) = a := by
  classical
  apply Subtype.ext
  funext y
  show backF H (ownerOf a) y = a.val y
  unfold backF ownerOf
  rcases a.val y with _ | (i | F)
  · rfl
  · simp only [embL, Option.map_some, Sum.map_inl, i.prop, dite_true]
  · simp only [embL, Option.map_some, Sum.map_inr,
      show IsFilterT τ F.val from (isFilterT_iff _).2 F.prop, dite_true]

/-- Owners with the given rows and sizes are the block assignments. -/
noncomputable def condEquiv {H : Finset (Fin n)} {k : Grid (Inside H ⊕ SourceFilter τ) (Bnd H)}
    (hf : DemandHall (residual (filterRows τ) H) (values k) ∧ Positive (values k)) :
    {o : Own n // Cond τ H k o} ≃ Asg H τ (rk k) (kk k) (ek k) n where
  toFun o := backA o.prop
  invFun a := ⟨ownerOf a, cond_ownerOf hf a⟩
  left_inv o := Subtype.ext (ownerOf_backA o.prop)
  right_inv a := backA_ownerOf hf a

open Classical in
theorem fiber_sum (H : Finset (Fin n)) (k : Grid (Inside H ⊕ SourceFilter τ) (Bnd H))
    (F : Own n → ℚ[X]) :
    (∑ o : Own n, if Cond τ H k o then F o else 0) =
      if DemandHall (residual (filterRows τ) H) (values k) ∧ Positive (values k) then
        ∑ a : Asg H τ (rk k) (kk k) (ek k) n, F (ownerOf a) else 0 := by
  by_cases hf : DemandHall (residual (filterRows τ) H) (values k) ∧ Positive (values k)
  · rw [itePos hf, ← sum_filter, sum_subtype (p := Cond τ H k) (univ.filter (Cond τ H k)) (by simp) F]
    exact Fintype.sum_equiv (condEquiv hf) _ _ fun o => by
      rw [← ownerOf_backA o.prop]
      rfl
  · rw [iteNeg hf]
    exact sum_eq_zero fun o _ => iteNeg (fun hc => hf (feas_of_cond hc)) _ _

end Reindex

end L4HBridge
