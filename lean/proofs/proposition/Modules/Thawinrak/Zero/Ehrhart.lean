import Thawinrak.Zero.Equal

/-
Bridge for the Lean4Human preorder-polytope target of Thawinrak Problem 6.4, written for this
submission. The target's lattice count by order-ideal inequalities equals the frozen Ehrhart count
of the TrureTuring row decompositions at zero weights.
-/

namespace L4HZero

open Finset L4HBridge ThawinrakRegroup

variable {n : ℕ} {τ : Fin n → Fin n → Prop}

/-- The order-ideal inequalities with ideals given as finite sets. -/
def IdealIneq (τ : Fin n → Fin n → Prop) (t : ℕ) (x : Fin n → ℕ) : Prop :=
  ∀ I : Finset (Fin n), (∀ a b, τ a b → b ∈ I → a ∈ I) → ∑ j ∈ I, x j ≤ t * I.card

theorem target_iff (τ : Fin n → Fin n → Prop) (t : ℕ) {d : ℕ} (p : Fin n → Fin d) :
    (∀ I : Fin n → Fin 2, thawinrakIdeal τ I →
      (((List.finRange n).filter fun j => I j == 1).map fun j => (p j).val).sum ≤
        t * ((List.finRange n).filter fun j => I j == 1).length) ↔
      IdealIneq τ t (fun j => (p j).val) := by
  constructor
  · intro h I hI
    have hfI : (univ.filter fun a => ((if a ∈ I then (1 : Fin 2) else 0) == 1) = true) = I := by
      ext a
      by_cases ha : a ∈ I <;> simp [ha]
    have key := h (fun j => if j ∈ I then 1 else 0) (by
      intro a b hab hb
      by_cases hbI : b ∈ I
      · simp [hI a b hab hbI]
      · simp [hbI] at hb)
    simp only [sum_finRange_filter, length_finRange_filter] at key
    rw [hfI] at key
    exact key
  · intro h I hI
    rw [sum_finRange_filter, length_finRange_filter]
    apply h
    intro a b hab hb
    simp only [mem_filter, mem_univ, true_and, beq_iff_eq] at hb ⊢
    exact hI a b hab hb

open Classical in
theorem hall_iff (hr : ∀ x, τ x x) (ht : ∀ x y z, τ x y → τ y z → τ x z) (t : ℕ)
    (x : Fin n → ℕ) :
    (∀ J : Finset (Fin n), ∑ j ∈ J, x j ≤ t * (univ.filter fun a => ∃ j ∈ J, τ a j).card) ↔
      IdealIneq τ t x := by
  constructor
  · intro h I hI
    have hN : (univ.filter fun a => ∃ j ∈ I, τ a j) = I := by
      ext a
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨j, hj, haj⟩ => hI a j haj hj, fun ha => ⟨a, ha, hr a⟩⟩
    have key := h I
    rw [hN] at key
    exact key
  · intro h J
    have hJN : J ⊆ univ.filter fun a => ∃ j ∈ J, τ a j := by
      intro a ha
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨a, ha, hr a⟩
    have hN : ∀ a b, τ a b → b ∈ (univ.filter fun a => ∃ j ∈ J, τ a j) →
        a ∈ (univ.filter fun a => ∃ j ∈ J, τ a j) := by
      intro a b hab hb
      simp only [mem_filter, mem_univ, true_and] at hb ⊢
      obtain ⟨j, hj, hbj⟩ := hb
      exact ⟨j, hj, ht a b j hab hbj⟩
    exact (sum_le_sum_of_subset hJN).trans (h _ hN)

open Classical in
theorem ideal_bound (ht : ∀ x y z, τ x y → τ y z → τ x z) (hr : ∀ x, τ x x) {t : ℕ}
    {x : Fin n → ℕ} (h : IdealIneq τ t x) (j : Fin n) : x j ≤ n * t := by
  have hI : ∀ a b, τ a b → b ∈ univ.filter (fun a => τ a j) →
      a ∈ univ.filter (fun a => τ a j) := by
    intro a b hab hb
    simp only [mem_filter, mem_univ, true_and] at hb ⊢
    exact ht a b j hab hb
  have hj : j ∈ univ.filter (fun a => τ a j) := by simp [hr j]
  calc x j ≤ ∑ i ∈ univ.filter (fun a => τ a j), x i :=
        single_le_sum (fun _ _ => Nat.zero_le _) hj
    _ ≤ t * (univ.filter (fun a => τ a j)).card := h _ hI
    _ ≤ t * n := Nat.mul_le_mul_left t ((card_le_univ _).trans (le_of_eq (Fintype.card_fin n)))
    _ = n * t := Nat.mul_comm t n

open Classical in
theorem target_card (τ : Fin n → Fin n → Prop) (t : ℕ) :
    thawinrakEhrhartCount τ t =
      (univ.filter fun p : Fin n → Fin (n * t + 1) => IdealIneq τ t (fun j => (p j).val)).card := by
  unfold thawinrakEhrhartCount
  rw [length_vectors_filter]
  apply congrArg Finset.card
  apply filter_congr
  intro p _
  simp only [decide_eq_true_eq]
  exact target_iff τ t p

theorem capacity_iff (hr : ∀ x, τ x x) (ht : ∀ x y z, τ x y → τ y z → τ x z) (t : ℕ)
    (x : Fin n → ℕ) :
    Capacity (filterRows τ)
        (dilatedWeights (fun F : SourceFilter τ => (fun _ => 0 : Finset (Fin n) → ℕ) F.val) t) x ↔
      IdealIneq τ t x := by
  classical
  rw [capacity_iff_blockHall τ (fun _ => 0) (fun _ _ => rfl) (adjB τ) (fun _ _ => Iff.rfl)
    (fun _ _ => Iff.rfl) (wtB _) (fun _ => rfl) (fun _ => rfl) t x, ← hall_iff hr ht]
  apply forall_congr'
  intro J
  apply Iff.of_eq
  congr 1
  rw [sum_filter, Fintype.sum_sum_type]
  simp only [adjB, wtB, mul_zero, ite_self, sum_const_zero, add_zero, mul_one, mem_filter,
    mem_univ, true_and]
  rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]

/-- The target's lattice count is the frozen Ehrhart count at zero weights. -/
theorem ehrhart_eq (τ : Fin n → Fin n → Prop) (hr : ∀ x, τ x x)
    (ht : ∀ x y z, τ x y → τ y z → τ x z) (t : ℕ) :
    thawinrakEhrhartCount τ t = ehrCount τ (fun _ => 0) t := by
  classical
  have hL : ehrCount τ (fun _ => 0) t = Nat.card {x : Fin n → ℕ //
      Capacity (filterRows τ)
        (dilatedWeights (fun F : SourceFilter τ => (fun _ => 0 : Finset (Fin n) → ℕ) F.val) t) x} := by
    unfold ehrCount
    exact lattice_count τ (fun _ => 0) (fun _ _ => rfl) (adjB τ) (fun _ _ => Iff.rfl)
      (fun _ _ => Iff.rfl) (wtB _) (fun _ => rfl) (fun _ => rfl) t
  rw [hL, target_card, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun p => ⟨fun j => (p.1 j).val, (capacity_iff hr ht t _).mpr p.2⟩
      invFun := fun x => ⟨fun j => ⟨x.1 j,
          Nat.lt_succ_of_le (ideal_bound ht hr ((capacity_iff hr ht t _).mp x.2) j)⟩,
        (capacity_iff hr ht t _).mp x.2⟩
      left_inv := fun p => Subtype.ext (funext fun j => Fin.ext rfl)
      right_inv := fun x => rfl }

end L4HZero
