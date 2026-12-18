import Thawinrak.Bridge.Marks

/-
Bridge for the Lean4Human preorder-filter target of Thawinrak Problem 6.4, written for this
submission. Local sums over the permutations of one block.
-/

namespace L4HBridge

open Finset Polynomial Equiv Equiv.Perm ThawinrakCycles ThawinrakRegroup

theorem cyc_eq_orbit {n : ℕ} (π : Perm (Fin n)) (a : Fin n) : cyc π a = orbit π a := by
  ext b
  simp only [cyc, mem_filter, mem_univ, true_and, mem_orbit]
  exact exists_fin_pow_iff π a b

theorem isCycMin_iff {n : ℕ} (π : Perm (Fin n)) (a : Fin n) :
    IsCycMin π a ↔ IsOrbitMin π a := by
  unfold IsCycMin IsOrbitMin
  rw [cyc_eq_orbit]
  simp only [mem_orbit]

/-- A product read at least points of orbits is the cycle-indexed weight. -/
theorem prod_eq_cycleWeight {r : ℕ} (ρ : Perm (Fin r)) (f : ℕ → ℚ[X]) (ψ : Fin r → ℚ[X])
    (h1 : ∀ i, IsOrbitMin ρ i → ψ i = f (orbit ρ i).card)
    (h2 : ∀ i, ¬ IsOrbitMin ρ i → ψ i = 1) :
    (∏ i, ψ i) = cycleWeight f (cycleLengths ρ) := by
  rw [← markProd_const ρ f, markProd]
  refine prod_congr rfl fun i _ => ?_
  split_ifs with h
  · exact h1 i h
  · exact h2 i h

theorem remaining_strictMono {r : ℕ} (b : Fin (r + 1)) :
    StrictMono fun j : Fin r => ((remainingEquiv b j : Subtype (Remaining b)) : Fin (r + 2)) :=
  fun _ _ h => Fin.succ_lt_succ_iff.mpr (Fin.strictMono_succAbove b h)

/-- The permutations fixing the two reserved positions are the extensions of permutations
of the remaining positions. -/
noncomputable def fixingEquiv {r : ℕ} (b : Fin (r + 1)) :
    Perm (Fin r) ≃ {ρ : Perm (Fin (r + 2)) // ρ 0 = 0 ∧ ρ b.succ = b.succ} := by
  classical
  refine Equiv.ofBijective (fun ρ' => ⟨ρ'.extendDomain (remainingEquiv b), ?_, ?_⟩) ⟨?_, ?_⟩
  · exact extendDomain_apply_not_subtype _ _ (fun h => h.1 rfl)
  · exact extendDomain_apply_not_subtype _ _ (fun h => h.2 rfl)
  · intro x y h
    exact extendDomainHom_injective (remainingEquiv b) (congrArg Subtype.val h)
  · rintro ⟨ρ, h0, hb⟩
    have hp : ∀ x, Remaining b (ρ x) ↔ Remaining b x := by
      intro x
      unfold Remaining
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun hx => h1 (by rw [hx, h0]), fun hx => h2 (by rw [hx, hb])⟩
      · rintro ⟨h1, h2⟩
        refine ⟨fun hx => h1 (ρ.injective (hx.trans h0.symm)),
          fun hx => h2 (ρ.injective (hx.trans hb.symm))⟩
    refine ⟨((remainingEquiv b).permCongr).symm (ρ.subtypePerm hp), ?_⟩
    apply Subtype.ext
    ext x
    by_cases hx : Remaining b x
    · rw [extendDomain_apply_subtype _ _ hx]
      simp [Equiv.permCongr_apply, subtypePerm_apply]
    · rw [extendDomain_apply_not_subtype _ _ hx]
      unfold Remaining at hx
      push Not at hx
      by_cases h : x = 0
      · rw [h, h0]
      · rw [hx h, hb]

theorem fixingEquiv_apply {r : ℕ} (b : Fin (r + 1)) (ρ' : Perm (Fin r)) (j : Fin r) :
    ((fixingEquiv b ρ').val ((remainingEquiv b j : Subtype (Remaining b)) : Fin (r + 2))) =
      ((remainingEquiv b (ρ' j) : Subtype (Remaining b)) : Fin (r + 2)) := by
  show (ρ'.extendDomain (remainingEquiv b)) _ = _
  exact extendDomain_apply_image _ _ _

/-- The principal local sum, for any position of the distinguished label. -/
theorem principal_local {r : ℕ} (b : Fin (r + 1)) (F : Perm (Fin (r + 2)) → ℚ[X])
    (ψ : Perm (Fin (r + 2)) → Fin (r + 2) → ℚ[X])
    (hF1 : ∀ ρ, ρ 0 = 0 ∧ ρ b.succ = b.succ → F ρ = ∏ i, ψ ρ i)
    (hF2 : ∀ ρ, ¬ (ρ 0 = 0 ∧ ρ b.succ = b.succ) → F ρ = 0)
    (hψ1 : ∀ ρ i, IsOrbitMin ρ i ∧ i ≠ 0 ∧ i ≠ b.succ → ψ ρ i = geom (orbit ρ i).card)
    (hψ2 : ∀ ρ i, ¬ (IsOrbitMin ρ i ∧ i ≠ 0 ∧ i ≠ b.succ) → ψ ρ i = 1) :
    (∑ ρ, F ρ) = ∑ ρ' : Perm (Fin r), cycleWeight geom (cycleLengths ρ') := by
  classical
  have hsplit : (∑ ρ, F ρ) =
      ∑ ρ : {ρ : Perm (Fin (r + 2)) // ρ 0 = 0 ∧ ρ b.succ = b.succ}, ∏ i, ψ ρ.val i := by
    rw [← sum_subtype (univ.filter fun ρ : Perm (Fin (r + 2)) => ρ 0 = 0 ∧ ρ b.succ = b.succ)
      (by simp) (fun ρ => ∏ i, ψ ρ i), sum_filter]
    exact sum_congr rfl fun ρ _ => by
      split_ifs with h
      · exact hF1 ρ h
      · exact hF2 ρ h
  rw [hsplit, ← (fixingEquiv b).sum_comp]
  refine sum_congr rfl fun ρ' _ => ?_
  set ρ := (fixingEquiv b ρ').val
  have hint : ∀ j, ρ ((remainingEquiv b j : Subtype (Remaining b)) : Fin (r + 2)) =
      ((remainingEquiv b (ρ' j) : Subtype (Remaining b)) : Fin (r + 2)) :=
    fixingEquiv_apply b ρ'
  rw [← Fintype.prod_subtype_mul_prod_subtype (Remaining b)]
  have hout : (∏ i : {x // ¬ Remaining b x}, ψ ρ i.val) = 1 := by
    refine prod_eq_one fun i _ => hψ2 ρ i.val fun h => i.prop ⟨h.2.1, h.2.2⟩
  rw [hout, mul_one, ← (remainingEquiv b).prod_comp]
  refine prod_eq_cycleWeight ρ' geom _ (fun j hj => ?_) (fun j hj => ?_)
  · have hrem := (remainingEquiv b j).prop
    rw [hψ1 ρ _ ⟨(isOrbitMin_intertwine_iff (remaining_strictMono b) ρ ρ' hint j).2 hj,
      hrem.1, hrem.2⟩]
    rw [orbit_card_intertwine (remaining_strictMono b).injective ρ ρ' hint j]
  · exact hψ2 ρ _ fun h =>
      hj ((isOrbitMin_intertwine_iff (remaining_strictMono b) ρ ρ' hint j).1 h.1)

end L4HBridge
