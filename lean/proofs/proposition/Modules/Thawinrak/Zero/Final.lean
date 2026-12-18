import Thawinrak.Zero.Ehrhart

/-
Bridge for the Lean4Human preorder-polytope target of Thawinrak Problem 6.4, written for this
submission. The zero-weight case of the frozen object count gives the target's magic expansion.
-/

namespace L4HZero

open Finset L4HBridge

open Classical in
theorem objectCount_eq {n : ℕ} (τ : Fin n → Fin n → Prop) (i : ℕ) :
    thawinrakObjectCount τ i =
      (univ.filter fun t : (Fin n → Fin (n + 1)) × (Fin n → Fin n) × (Fin n → Fin (n + 1)) =>
        thawinrakSizesAdmissible τ t.1 ∧ thawinrakDecoration t.1 t.2.1 t.2.2 ∧
          thawinrakStatistic t.1 t.2.2 = i).card := by
  unfold thawinrakObjectCount
  simp only [sum_vectors_filter, sum_vectors, length_vectors_filter, decide_eq_true_eq]
  simp only [card_filter, Fintype.sum_prod_type]
  rw [sum_filter]
  apply sum_congr rfl
  intro s _
  by_cases hs : thawinrakSizesAdmissible τ s
  · simp only [hs, true_and, ↓reduceIte]
  · simp only [hs, false_and, ↓reduceIte, sum_const_zero]

/-- Thawinrak's magic coefficients of the preorder polytope count the decorated words. -/
theorem targetZero : ∀ (n : Nat) (τ : Fin n → Fin n → Prop), (∀ x, τ x x) →
    (∀ x y z, τ x y → τ y z → τ x z) →
    ∀ t : Nat,
      ((List.range n).map fun j => j + 1).prod * thawinrakEhrhartCount τ t =
        ((List.finRange (n + 1)).map fun i =>
          thawinrakObjectCount τ i.val * t ^ i.val * (1 + t) ^ (n - i.val)).sum := by
  intro n τ hr ht t
  rw [prod_range_succ_eq, ehrhart_eq τ hr ht, main_count n τ hr ht (fun _ => 0) (fun _ _ => rfl) t,
    sum_finRange_succ (fun i => thawinrakObjectCount τ i * t ^ i * (1 + t) ^ (n - i))]
  apply sum_congr rfl
  intro i _
  rw [objectCount_eq, count_eq]

end L4HZero
