import Thawinrak.Zero.Marks

/-
Bridge for the Lean4Human preorder-polytope target of Thawinrak Problem 6.4, written for this
submission. The target's admissible sizes are the frozen Hall-admissible principal owners: every
block has size zero or at least two, the sizes fit in the ground set, and Hall's inequalities hold.
-/

namespace L4HZero

open Finset Equiv Equiv.Perm L4HBridge

variable {n : ℕ}

open Classical in
/-- Hall's inequalities for the excess block sizes, over sets of nonempty block names. -/
def HallF (τ : Fin n → Fin n → Prop) (sz : Fin n → ℕ) : Prop :=
  ∀ A : Finset (Fin n), (∀ x ∈ A, 0 < sz x) →
    ∑ x ∈ A, (sz x - 1) ≤ (univ.filter fun y => sz y = 0 ∧ ∃ x ∈ A, τ x y).card

variable {sz : Fin n → ℕ}

theorem demandB_inl (hle : tot sz ≤ n) (w : Perm (Fin n)) (x : Fin n) :
    demandB (ownW sz w) (Sum.inl x) = sz x - 1 := by
  show pSize (ownW sz w) x - 1 = sz x - 1
  rw [pSize_ownW hle]

theorem demandB_inr (w : Perm (Fin n)) (J : Finset (Fin n)) :
    demandB (ownW sz w) (Sum.inr J) = 0 := by
  classical
  show bSize (ownW sz w) (Sum.inr J) = 0
  unfold bSize
  rw [card_eq_zero, filter_eq_empty_iff]
  intro l _
  exact ownW_ne_inr

theorem hallAd_word_iff (τ : Fin n → Fin n → Prop) (hle : tot sz ≤ n) (w : Perm (Fin n)) :
    HallAd τ (ownW sz w) ↔ HallF τ sz := by
  classical
  unfold HallAd HallF
  constructor
  · intro h A _
    have hA := h (A.map ⟨Sum.inl, Sum.inl_injective⟩)
    rw [sum_map] at hA
    calc ∑ x ∈ A, (sz x - 1) = ∑ x ∈ A, demandB (ownW sz w) (Sum.inl x) :=
          sum_congr rfl fun x _ => (demandB_inl hle w x).symm
      _ ≤ _ := hA
      _ ≤ _ := card_le_card fun y hy => by
          simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk] at hy ⊢
          obtain ⟨h0, b, ⟨x, hx, rfl⟩, hb⟩ := hy
          rw [pSize_ownW hle] at h0
          exact ⟨h0, x, hx, hb⟩
  · intro h chosen
    set A := univ.filter fun x => Sum.inl x ∈ chosen ∧ 0 < sz x with hAdef
    have hpos : ∀ x ∈ A, 0 < sz x := fun x hx => by
      rw [hAdef, mem_filter] at hx
      exact hx.2.2
    have hsub : A.map ⟨Sum.inl, Sum.inl_injective⟩ ⊆ chosen := by
      intro b hb
      rw [mem_map] at hb
      obtain ⟨x, hx, rfl⟩ := hb
      rw [hAdef, mem_filter] at hx
      exact hx.2.1
    have hsum : chosen.sum (demandB (ownW sz w)) = ∑ x ∈ A, (sz x - 1) := by
      rw [← sum_subset hsub, sum_map]
      · exact sum_congr rfl fun x _ => demandB_inl hle w x
      · intro b _ hb
        rcases b with x | J
        · rw [demandB_inl hle w x]
          by_cases hx : 0 < sz x
          · exact absurd (mem_map_of_mem _ (by rw [hAdef, mem_filter]; exact ⟨mem_univ _,
              by assumption, hx⟩)) hb
          · omega
        · exact demandB_inr w J
    rw [hsum]
    calc ∑ x ∈ A, (sz x - 1) ≤ _ := h A hpos
      _ ≤ _ := card_le_card fun y hy => by
          simp only [mem_filter, mem_univ, true_and] at hy ⊢
          obtain ⟨h0, x, hx, hxy⟩ := hy
          rw [hAdef, mem_filter] at hx
          rw [pSize_ownW hle]
          exact ⟨h0, Sum.inl x, hx.2.1, hxy⟩

theorem adm_iff (τ : Fin n → Fin n → Prop) (s : Fin n → Fin (n + 1)) :
    thawinrakSizesAdmissible τ s ↔
      SzOK (fun y => (s y).val) ∧ HallF τ (fun y => (s y).val) := by
  classical
  unfold thawinrakSizesAdmissible
  dsimp only
  simp only [length_finRange_filter, sum_finRange_filter, sum_finRange, beq_iff_eq,
    decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2⟩, fun B hB => ?_⟩
    let A : Fin n → Fin 2 := fun x => if x ∈ B then 1 else 0
    have hA : ∀ x, A x = 1 ↔ x ∈ B := fun x => by
      by_cases hx : x ∈ B <;> simp [A, hx]
    have e1 : (univ.filter fun x => A x = 1) = B := by
      ext x
      simp only [mem_filter, mem_univ, true_and]
      exact hA x
    have h4 := h3 A (fun x hx => hB x ((hA x).1 hx))
    calc ∑ x ∈ B, ((s x).val - 1) = ∑ x ∈ univ.filter (fun x => A x = 1), ((s x).val - 1) := by
          rw [e1]
      _ ≤ _ := h4
      _ ≤ _ := card_le_card fun y hy => by
          simp only [mem_filter, mem_univ, true_and] at hy ⊢
          obtain ⟨h0, x, hx, hxy⟩ := hy
          exact ⟨h0, x, (hA x).1 hx, hxy⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, h2, fun A hA => ?_⟩
    have h4 := h3 (univ.filter fun x => A x = 1) (fun x hx => by
      rw [mem_filter] at hx
      exact hA x hx.2)
    calc _ ≤ _ := h4
      _ ≤ _ := card_le_card fun y hy => by
          simp only [mem_filter, mem_univ, true_and] at hy ⊢
          obtain ⟨h0, x, hx, hxy⟩ := hy
          exact ⟨h0, x, hx, hxy⟩

end L4HZero
