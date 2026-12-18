import Thawinrak.Bridge.Owner

/-
Bridge for the Lean4Human preorder-filter target of Thawinrak Problem 6.4, written for this
submission. Counting the distinguished labels of an owner and comparing with the block weights.
-/

namespace L4HBridge

open Finset Polynomial Equiv Equiv.Perm ThawinrakCycles ThawinrakRegroup

section Owner
variable {n : ℕ} {τ : Fin n → Fin n → Prop} {H : Finset (Fin n)}
variable {r : Inside H → ℕ} {k : SourceFilter τ → ℕ} {ell : ℕ}
variable (v : Finset (Fin n) → ℕ)

theorem sum_ite_one {ι : Type*} [Fintype ι] (p : ι → Prop) {dp : DecidablePred p} :
    (∑ i, @ite ℚ[X] (p i) (dp i) 1 0) = ((@Finset.filter ι p dp univ).card : ℚ[X]) := by
  rw [Finset.sum_boole]

def DistPt (o : Own n) (x : Fin n) : Option (Fin n) → Prop
  | none => pSize o x = 0
  | some label => o label = some (Sum.inl x) ∧ ¬ IsLeastL o x label

theorem distOK_iff (o : Own n) (d : Fin n → Option (Fin n)) :
    DistOK o d ↔ ∀ x, DistPt o x (d x) := by
  refine forall_congr' fun x => ?_
  rcases d x with _ | y <;> exact Iff.rfl

/-- The increasing enumeration of one principal block. -/
noncomputable def ordP (a : Asg H τ r k ell n) (x : Inside H) (i : Fin (r x + 2)) : Fin n :=
  (orderedFiber _ a (some (Sum.inl x)) i).val

theorem ordP_injective (a : Asg H τ r k ell n) (x : Inside H) : Function.Injective (ordP a x) :=
  (orderedFiber_strictMono a (some (Sum.inl x))).injective

theorem owner_ordP (a : Asg H τ r k ell n) (x : Inside H) (i : Fin (r x + 2)) :
    ownerOf a (ordP a x i) = some (Sum.inl x.val) :=
  owner_ordFib a (some (Sum.inl x)) i

theorem isLeastL_ordP (a : Asg H τ r k ell n) (x : Inside H) (i : Fin (r x + 2)) :
    IsLeastL (ownerOf a) x.val (ordP a x i) ↔ i = 0 := by
  show IsLeastL (ownerOf a) x.val (orderedFiber _ a (some (Sum.inl x)) i).val ↔ i = 0
  refine (isLeastL_ordFib a (some (Sum.inl x)) i x.val).trans ?_
  constructor
  · rintro ⟨_, h⟩
    exact Fin.ext h
  · rintro rfl
    exact ⟨⟨x.prop, rfl⟩, rfl⟩

theorem ordP_surj (a : Asg H τ r k ell n) (x : Inside H) (y : Fin n)
    (hy : ownerOf a y = some (Sum.inl x.val)) : ∃ i, ordP a x i = y := by
  have hay : a.val y = some (Sum.inl x) := embL_injective hy
  exact exists_pos a _ y hay

open Classical in
theorem dist_count_point (a : Asg H τ r k ell n) (x : Fin n) :
    (∑ u : Option (Fin n), if DistPt (ownerOf a) x u then (1 : ℚ[X]) else 0) =
      if h : x ∈ H then ((r ⟨x, h⟩ + 1 : ℕ) : ℚ[X]) else 1 := by
  rw [Fintype.sum_option]
  by_cases hx : x ∈ H
  · rw [dite_eq_left hx, iteNeg (by unfold DistPt; rw [pSize_ownerOf, dite_eq_left hx]; omega), zero_add]
    refine (sum_ite_one (fun label : Fin n => DistPt (ownerOf a) x (some label))).trans ?_
    congr 1
    set x' : Inside H := ⟨x, hx⟩
    refine (congrArg Finset.card (?_ : _ =
        ((univ : Finset (Fin (r x' + 2))).filter (· ≠ 0)).map ⟨ordP a x', ordP_injective a x'⟩)).trans ?_
    · ext label
      rw [mem_filter, mem_map]
      simp only [mem_univ, true_and, Function.Embedding.coeFn_mk, mem_filter]
      unfold DistPt
      constructor
      · rintro ⟨ho, hnl⟩
        obtain ⟨i, hi⟩ := ordP_surj a x' label ho
        refine ⟨i, fun h0 => hnl ?_, hi⟩
        rw [← hi, h0]
        exact (isLeastL_ordP a x' 0).2 rfl
      · rintro ⟨i, hi0, rfl⟩
        exact ⟨owner_ordP a x' i, fun hl => hi0 ((isLeastL_ordP a x' i).1 hl)⟩
    · rw [card_map, filter_ne', card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      simp
  · rw [dite_eq_right hx, itePos (by unfold DistPt; rw [pSize_ownerOf, dite_eq_right hx]), sum_eq_zero,
      add_zero]
    intro label _
    refine iteNeg (fun h => hx ?_) _ _
    obtain ⟨h', _⟩ := embL_eq_inl.1 h.1
    exact h'

open Classical in
theorem dist_count (a : Asg H τ r k ell n) :
    (∑ d : Fin n → Option (Fin n), if DistOK (ownerOf a) d then (1 : ℚ[X]) else 0) =
      ∏ x : Inside H, ((r x + 1 : ℕ) : ℚ[X]) := by
  calc _ = ∑ d : Fin n → Option (Fin n), ∏ x,
        (if DistPt (ownerOf a) x (d x) then (1 : ℚ[X]) else 0) := by
        refine sum_congr rfl fun d _ => ?_
        rw [prod_ite_zero, prod_const_one]
        by_cases h : DistOK (ownerOf a) d
        · rw [itePos h, itePos (fun x _ => (distOK_iff _ _).1 h x)]
        · rw [iteNeg h, iteNeg (fun hh => h ((distOK_iff _ _).2 fun x => hh x (mem_univ x)))]
    _ = ∏ x, ∑ u : Option (Fin n), (if DistPt (ownerOf a) x u then (1 : ℚ[X]) else 0) :=
        (Fintype.prod_sum (fun x (u : Option (Fin n)) =>
          if DistPt (ownerOf a) x u then (1 : ℚ[X]) else 0)).symm
    _ = ∏ x : Fin n, if h : x ∈ H then ((r ⟨x, h⟩ + 1 : ℕ) : ℚ[X]) else 1 :=
        prod_congr rfl fun x _ => dist_count_point a x
    _ = ∏ x ∈ H, if h : x ∈ H then ((r ⟨x, h⟩ + 1 : ℕ) : ℚ[X]) else 1 :=
        (prod_subset (subset_univ H) (fun x _ hx => dite_eq_right hx)).symm
    _ = ∏ x ∈ H.attach, if h : x.val ∈ H then ((r ⟨x.val, h⟩ + 1 : ℕ) : ℚ[X]) else 1 :=
        (prod_attach H (fun x => if h : x ∈ H then ((r ⟨x, h⟩ + 1 : ℕ) : ℚ[X]) else 1)).symm
    _ = ∏ x ∈ H.attach, ((r x + 1 : ℕ) : ℚ[X]) := prod_congr rfl fun x _ => dite_eq_left x.prop
    _ = _ := rfl

open Classical in
theorem owner_sum (a : Asg H τ r k ell n) :
    (∑ d : Fin n → Option (Fin n), ∑ π : Perm (Fin n),
      if DistOK (ownerOf a) d ∧ PermOK (ownerOf a) d π then
        ∏ y, labelW v (ownerOf a) d π y else 0) =
      (∏ x : Inside H, ((r x + 1 : ℕ) : ℚ[X])) * ∏ l, localB v r k ell l := by
  rw [← dist_count a, sum_mul]
  refine sum_congr rfl fun d _ => ?_
  by_cases hd : DistOK (ownerOf a) d
  · rw [itePos hd, one_mul, ← perm_sum v a hd]
    refine sum_congr rfl fun π _ => ?_
    by_cases hp : PermOK (ownerOf a) d π
    · rw [itePos ⟨hd, hp⟩, itePos hp]
    · rw [iteNeg (fun h => hp h.2), iteNeg hp]
  · rw [iteNeg hd, zero_mul]
    exact sum_eq_zero fun π _ => iteNeg (fun h => hd h.1) _ _

theorem owner_tt (_a : Asg H τ r k ell n) :
    (X : ℚ[X]) ^ H.card * ((∏ x : Inside H, ((r x + 1 : ℕ) : ℚ[X])) * ∏ l, localB v r k ell l) =
      ∏ l, ∑ σ : BlockPerm r k ell l, blockWeight r k (fun j => v j.val) ell l σ := by
  have hnone : (∑ σ : BlockPerm r k ell none, blockWeight r k (fun j => v j.val) ell none σ) =
      localB v r k ell none := Fintype.sum_equiv (Equiv.refl _) _ _ (fun _ => rfl)
  have hinl : ∀ x, (∑ σ : BlockPerm r k ell (some (Sum.inl x)),
      blockWeight r k (fun j => v j.val) ell (some (Sum.inl x)) σ) =
      X * (((r x + 1 : ℕ) : ℚ[X]) * localB v r k ell (some (Sum.inl x))) := by
    intro x
    rw [show (∑ σ : BlockPerm r k ell (some (Sum.inl x)),
        blockWeight r k (fun j => v j.val) ell (some (Sum.inl x)) σ) =
        ∑ σ : Anchored (r x), X * cycleWeight geom (remainingLengths σ) from
      Fintype.sum_equiv (Equiv.refl _) _ _ (fun _ => rfl)]
    rw [anchored_weighted_sum]
    simp only [localB]
    push_cast
    ring
  have hinr : ∀ j, (∑ σ : BlockPerm r k ell (some (Sum.inr j)),
      blockWeight r k (fun j => v j.val) ell (some (Sum.inr j)) σ) =
      localB v r k ell (some (Sum.inr j)) := fun j =>
    Fintype.sum_equiv (Equiv.refl _) _ _ (fun _ => rfl)
  rw [Fintype.prod_option, Fintype.prod_sum_type]
  conv_rhs => rw [Fintype.prod_option, Fintype.prod_sum_type]
  rw [hnone]
  simp only [hinl, hinr]
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_univ, Fintype.card_coe]
  ring

end Owner

end L4HBridge
