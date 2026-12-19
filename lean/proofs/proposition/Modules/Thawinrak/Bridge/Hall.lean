import Thawinrak.Bridge.OwnerCount

/-
Bridge for the Lean4Human preorder-filter target of Thawinrak Problem 6.4, written for this
submission. The Hall condition of an owner and the demand condition of its blocks.
-/

namespace L4HBridge

open Finset Polynomial Equiv Equiv.Perm ThawinrakCycles ThawinrakRegroup

section Hall
variable {n : ℕ} {τ : Fin n → Fin n → Prop} {H : Finset (Fin n)}
variable {r : Inside H → ℕ} {k : SourceFilter τ → ℕ} {ell : ℕ}

theorem isFilterT_iff (J : Finset (Fin n)) :
    IsFilterT τ J ↔ (J.Nonempty ∧ ∀ i ∈ J, ∀ j, τ i j → j ∈ J) := by
  unfold IsFilterT
  exact and_congr Iff.rfl ⟨fun h i hi j hij => h i j hi hij, fun h i j hi hij => h i hi j hij⟩

theorem embL_eq_inr {l : Option (Inside H ⊕ SourceFilter τ)} {J : Finset (Fin n)} :
    embL l = some (Sum.inr J) ↔ ∃ h : IsFilterT τ J, l = some (Sum.inr ⟨J, (isFilterT_iff J).1 h⟩) := by
  constructor
  · intro h
    rcases l with _ | (y | G)
    · exact absurd h (by simp [embL])
    · exact absurd h (by simp [embL])
    · have hy : G.val = J := by simpa [embL] using h
      subst hy
      exact ⟨(isFilterT_iff _).2 G.prop, rfl⟩
  · rintro ⟨_, rfl⟩
    rfl

open Classical in
theorem bSize_ownerOf (a : Asg H τ r k ell n) (J : Finset (Fin n)) :
    bSize (ownerOf a) (Sum.inr J) =
      if h : IsFilterT τ J then k ⟨J, (isFilterT_iff J).1 h⟩ else 0 := by
  classical
  unfold bSize ownerOf
  split_ifs with h
  · refine Eq.trans ?_ (card_fiber a (some (Sum.inr ⟨J, (isFilterT_iff J).1 h⟩)))
    congr 1
    ext y
    simp only [mem_filter, mem_univ, true_and, embL_eq_inr]
    exact ⟨fun ⟨_, hy⟩ => hy, fun hy => ⟨h, hy⟩⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro y _ hy
    obtain ⟨h', _⟩ := embL_eq_inr.1 hy
    exact h h'

/-- The blocks of the presentation, as blocks of the target. -/
def blockOf : Inside H ⊕ SourceFilter τ → Blk n := Sum.map Subtype.val Subtype.val

theorem blockOf_injective : Function.Injective (blockOf (H := H) (τ := τ)) :=
  Sum.map_injective.2 ⟨Subtype.val_injective, Subtype.val_injective⟩

theorem adj_blockOf (l : Inside H ⊕ SourceFilter τ) (y : Fin n) :
    adjB τ (blockOf l) y ↔ y ∈ filterRows τ (Sum.map Subtype.val id l) := by
  rcases l with i | F
  · exact (mem_filterRows_inl τ i.val y).symm
  · exact (mem_filterRows_inr τ F y).symm

open Classical in
theorem card_biUnion_residual (J : Finset (Inside H ⊕ SourceFilter τ)) :
    (J.biUnion (residual (filterRows τ) H)).card =
      (univ.filter fun y : Fin n => y ∉ H ∧ ∃ l ∈ J, adjB τ (blockOf l) y).card := by
  classical
  rw [← card_map (Function.Embedding.subtype _)]
  congr 1
  ext y
  simp only [mem_map, mem_biUnion, ThawinrakRegroup.residual, Finset.mem_subtype,
    Function.Embedding.coe_subtype,
    mem_filter, mem_univ, true_and, adj_blockOf]
  constructor
  · rintro ⟨y', ⟨l, hl, hy⟩, rfl⟩
    exact ⟨y'.prop, l, hl, hy⟩
  · rintro ⟨hy, l, hl, hyl⟩
    exact ⟨⟨y, hy⟩, ⟨l, hl, hyl⟩, rfl⟩

theorem pSize_eq_zero_iff (a : Asg H τ r k ell n) (y : Fin n) :
    pSize (ownerOf a) y = 0 ↔ y ∉ H := by
  rw [pSize_ownerOf]
  split_ifs with h <;> simp [h]

theorem demand_blockOf (a : Asg H τ r k ell n) (l : Inside H ⊕ SourceFilter τ) :
    demandB (ownerOf a) (blockOf l) = Sum.elim (fun i => r i + 1) k l := by
  rcases l with i | F
  · show pSize (ownerOf a) i.val - 1 = r i + 1
    rw [pSize_ownerOf, dite_eq_left i.prop]
    rfl
  · show bSize (ownerOf a) (Sum.inr F.val) = k F
    rw [bSize_ownerOf, dite_eq_left ((isFilterT_iff _).2 F.prop)]

theorem demand_off (a : Asg H τ r k ell n) (b : Blk n) (hb : ∀ l : Inside H ⊕ SourceFilter τ, blockOf l ≠ b) :
    demandB (ownerOf a) b = 0 := by
  rcases b with x | J
  · show pSize (ownerOf a) x - 1 = 0
    rw [pSize_ownerOf, dite_eq_right (fun h => hb (Sum.inl ⟨x, h⟩) rfl)]
  · show bSize (ownerOf a) (Sum.inr J) = 0
    rw [bSize_ownerOf, dite_eq_right (fun h => hb (Sum.inr ⟨J, (isFilterT_iff J).1 h⟩) rfl)]

open Classical in
theorem hall_iff (a : Asg H τ r k ell n) :
    HallAd τ (ownerOf a) ↔
      DemandHall (residual (filterRows τ) H) (Sum.elim (fun i => r i + 1) k) := by
  classical
  unfold HallAd DemandHall
  constructor
  · intro h J
    have := h (J.map ⟨blockOf, blockOf_injective⟩)
    rw [sum_map] at this
    simp only [Function.Embedding.coeFn_mk, demand_blockOf] at this
    rw [card_biUnion_residual]
    refine this.trans (le_of_eq ?_)
    congr 1
    ext y
    simp only [mem_filter, mem_univ, true_and, pSize_eq_zero_iff, mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hy, _, ⟨l, hl, rfl⟩, hadj⟩
      exact ⟨hy, l, hl, hadj⟩
    · rintro ⟨hy, l, hl, hadj⟩
      exact ⟨hy, _, ⟨l, hl, rfl⟩, hadj⟩
  · intro h chosen
    let J : Finset (Inside H ⊕ SourceFilter τ) := univ.filter fun l => blockOf l ∈ chosen
    have hsum : chosen.sum (demandB (ownerOf a)) =
        ∑ l ∈ J, Sum.elim (fun i => r i + 1) k l := by
      rw [← sum_subset (filter_subset (fun b => ∃ l : Inside H ⊕ SourceFilter τ, blockOf l = b) chosen)]
      · have : chosen.filter (fun b => ∃ l : Inside H ⊕ SourceFilter τ, blockOf l = b) =
            J.map ⟨blockOf, blockOf_injective⟩ := by
          ext b
          simp only [mem_filter, mem_map, Function.Embedding.coeFn_mk, J, mem_univ, true_and]
          constructor
          · rintro ⟨hb, l, rfl⟩
            exact ⟨l, hb, rfl⟩
          · rintro ⟨l, hb, rfl⟩
            exact ⟨hb, l, rfl⟩
        rw [this, sum_map]
        exact sum_congr rfl fun l _ => demand_blockOf a l
      · intro b _ hb
        simp only [mem_filter, not_and] at hb
        exact demand_off a b fun l hl => hb ‹_› ⟨l, hl⟩
    rw [hsum]
    refine (h J).trans ?_
    rw [card_biUnion_residual]
    refine card_le_card fun y => ?_
    simp only [mem_filter, mem_univ, true_and, pSize_eq_zero_iff, J]
    rintro ⟨hy, l, hl, hadj⟩
    exact ⟨hy, _, hl, hadj⟩

end Hall

end L4HBridge
