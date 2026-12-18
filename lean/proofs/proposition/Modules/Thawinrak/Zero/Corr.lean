import Thawinrak.Zero.Base

/-
Bridge for the Lean4Human preorder-polytope target of Thawinrak Problem 6.4, written for this
submission. A decorated word of the target gives a valid frozen object with no filter blocks and
the same statistic; a valid frozen object at zero weights owns no label by a filter block and
carries no colors.
-/

namespace L4HZero

open Finset Equiv Equiv.Perm L4HBridge

variable {n : ℕ}

noncomputable def toPerm (f : Fin n → Fin n) : Perm (Fin n) :=
  if h : Function.Injective f then Equiv.ofBijective f (Finite.injective_iff_bijective.mp h)
  else 1

theorem toPerm_apply {f : Fin n → Fin n} (h : Function.Injective f) : ⇑(toPerm f) = f := by
  unfold toPerm
  rw [dif_pos h]
  rfl

theorem toPerm_coe (w : Perm (Fin n)) : toPerm ⇑w = w :=
  Equiv.ext fun p => congrFun (toPerm_apply w.injective) p

theorem statistic_eq (s m : Fin n → Fin (n + 1)) :
    thawinrakStatistic s m = (univ.filter fun x => 0 < (s x).val).card + ∑ j, (m j).val := by
  unfold thawinrakStatistic
  rw [length_finRange_filter, sum_finRange]
  congr 2

theorem stat_word {sz : Fin n → ℕ} (hle : tot sz ≤ n) (w : Perm (Fin n))
    (m : Fin n → Fin (n + 1)) :
    stat (ownW sz w) (fun l => m (w⁻¹ l)) =
      (univ.filter fun x => 0 < sz x).card + ∑ j, (m j).val := by
  classical
  unfold stat
  congr 1
  · congr 1
    apply filter_congr
    intro x _
    rw [pSize_ownW hle]
  · exact Equiv.sum_comp w⁻¹ (fun j => (m j).val)

theorem deco_iff (s m : Fin n → Fin (n + 1)) (w : Perm (Fin n)) :
    thawinrakDecoration s w m ↔ FirstOK (fun y => (s y).val) w ∧
      ((∀ j, (∀ x, ¬ thawinrakCycleStart s w x j) → m j = 0) ∧
        ∀ x j, thawinrakCycleStart s w x j → (m j).val ≤ thawinrakCycleLength s w x j) := by
  unfold thawinrakDecoration FirstOK
  simp only [blockStart_eq]
  constructor
  · rintro ⟨_, h1, h2, h3⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨w.injective, h1, h2, h3⟩

theorem valid_word (τ : Fin n → Fin n → Prop) (s : Fin n → Fin (n + 1))
    (hS : SzOK (fun y => (s y).val)) {w : Perm (Fin n)} (hF : FirstOK (fun y => (s y).val) w)
    {T : ℕ} (m : Fin n → Fin (n + 1)) :
    Valid τ (fun _ => 0) ((ownW (fun y => (s y).val) w, distW (fun y => (s y).val) w,
        foata (loR (fun y => (s y).val)) (hiR (fun y => (s y).val)) w, fun l => m (w⁻¹ l),
        fun _ => 0) : Obj n T) ↔
      HallF τ (fun y => (s y).val) ∧
        ((∀ j, (∀ x, ¬ thawinrakCycleStart s w x j) → m j = 0) ∧
          ∀ x j, thawinrakCycleStart s w x j → (m j).val ≤ thawinrakCycleLength s w x j) := by
  unfold Valid
  constructor
  · rintro ⟨hH, _, _, _, hM⟩
    exact ⟨(hallAd_word_iff τ hS.le w).1 hH, (markOK_iff s hS hF m).1 hM⟩
  · rintro ⟨hH, hM⟩
    exact ⟨(hallAd_word_iff τ hS.le w).2 hH, fun J _ => demandB_inr w J, distOK_word hS hF,
      permOK_word hS hF, (markOK_iff s hS hF m).2 hM⟩

theorem owner_pow {o : Own n} {d : Fin n → Option (Fin n)} {π : Perm (Fin n)}
    (hP : PermOK o d π) (l : Fin n) (k : ℕ) : o ((π ^ k) l) = o l := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Perm.mul_apply, (hP _).1, ih]

theorem no_inr {T : ℕ} {o : Own n} {d : Fin n → Option (Fin n)} {π : Perm (Fin n)}
    {mk : Fin n → Fin (n + 1)} {c : Fin n → Fin (T + 1)} (hD : DistOK o d) (hP : PermOK o d π)
    (hM : MarkOK (fun _ => 0) o d π mk c) (l : Fin n) (J : Finset (Fin n)) :
    o l ≠ some (Sum.inr J) := by
  classical
  intro hl
  have hne : (cyc π l).Nonempty := ⟨l, mem_cyc.2 (SameCycle.refl π l)⟩
  have hla : π.SameCycle l ((cyc π l).min' hne) := mem_cyc.1 (min'_mem _ hne)
  have hoa : o ((cyc π l).min' hne) = some (Sum.inr J) := by
    obtain ⟨k, hk⟩ := hla.exists_nat_pow_eq
    rw [← hk, owner_pow hP, hl]
  have hmin : IsCycMin π ((cyc π l).min' hne) := fun other ho =>
    min'_le _ _ (mem_cyc.2 (hla.trans (mem_cyc.1 ho)))
  have hres : ¬ Reserved o d ((cyc π l).min' hne) := by
    rintro ⟨x, hx | hx⟩
    · rw [hx.1] at hoa
      exact absurd hoa (by simp)
    · have h0 := (distOK_iff o d).1 hD x
      rw [hx] at h0
      obtain ⟨h1, _⟩ : o ((cyc π l).min' hne) = some (Sum.inl x) ∧
          ¬ IsLeastL o x ((cyc π l).min' hne) := h0
      rw [h1] at hoa
      exact absurd hoa (by simp)
  have h := (hM ((cyc π l).min' hne)).1 ⟨hmin, hres⟩
  unfold MarkCase at h
  rw [hoa] at h
  obtain ⟨_, _, h1, h2⟩ := h
  simp only at h2
  omega

theorem colors_zero (c : Fin n → Fin ((univ.sum fun _ : Finset (Fin n) => (0 : ℕ)) + 1)) :
    c = fun _ => 0 := by
  funext l
  apply Fin.ext
  have h := (c l).isLt
  simp only [sum_const_zero, zero_add, Nat.lt_one_iff] at h
  simp [h]

theorem pSize_le (o : Own n) (x : Fin n) : pSize o x ≤ n := by
  rw [pSize_eq_card]
  exact (card_le_univ _).trans (Fintype.card_fin n).le

end L4HZero
