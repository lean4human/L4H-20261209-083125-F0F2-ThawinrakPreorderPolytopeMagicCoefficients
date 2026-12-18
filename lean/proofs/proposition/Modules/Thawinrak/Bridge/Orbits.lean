import Thawinrak.Problem64

/-
Bridge for the Lean4Human preorder-filter target of Thawinrak Problem 6.4, written for this
submission. Orbits of permutations, their least points, and transport of both along an
order embedding that intertwines two permutations.
-/

namespace L4HBridge

open Finset Equiv Equiv.Perm

section Orbits
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The orbit of a point under a permutation. -/
noncomputable def orbit (π : Perm α) (a : α) : Finset α := by
  classical
  exact univ.filter fun b => π.SameCycle a b

theorem mem_orbit {π : Perm α} {a b : α} : b ∈ orbit π a ↔ π.SameCycle a b := by
  classical
  unfold orbit
  simp only [mem_filter, mem_univ, true_and]

/-- The point is the least point of its orbit. -/
def IsOrbitMin [LinearOrder α] (π : Perm α) (a : α) : Prop :=
  ∀ b, π.SameCycle a b → a ≤ b

/-- One factor for each orbit, read at its least point. -/
noncomputable def markProd {R : Type*} [CommMonoid R] [LinearOrder α] (π : Perm α)
    (g : α → ℕ → R) : R := by
  classical
  exact ∏ a, if IsOrbitMin π a then g a (orbit π a).card else 1

end Orbits

section Transport
variable {α β : Type*}

theorem pow_apply_intertwine (ι : α → β) (π : Perm β) (ρ : Perm α)
    (h : ∀ a, π (ι a) = ι (ρ a)) (k : ℕ) (a : α) : (π ^ k) (ι a) = ι ((ρ ^ k) a) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Perm.mul_apply, ih, h, pow_succ', Perm.mul_apply]

theorem sameCycle_intertwine_iff [Finite α] [Finite β] (ι : α → β) (π : Perm β) (ρ : Perm α)
    (h : ∀ a, π (ι a) = ι (ρ a)) (a : α) (y : β) :
    π.SameCycle (ι a) y ↔ ∃ a', ι a' = y ∧ ρ.SameCycle a a' := by
  constructor
  · intro hs
    obtain ⟨k, hk⟩ := hs.exists_nat_pow_eq
    refine ⟨(ρ ^ k) a, by rw [← pow_apply_intertwine ι π ρ h, hk], ⟨(k : ℤ), ?_⟩⟩
    rw [zpow_natCast]
  · rintro ⟨a', rfl, hs⟩
    obtain ⟨k, hk⟩ := hs.exists_nat_pow_eq
    refine ⟨(k : ℤ), ?_⟩
    rw [zpow_natCast, pow_apply_intertwine ι π ρ h, hk]

theorem isOrbitMin_intertwine_iff [LinearOrder α] [LinearOrder β] [Finite α] [Finite β]
    {ι : α → β} (hι : StrictMono ι) (π : Perm β) (ρ : Perm α)
    (h : ∀ a, π (ι a) = ι (ρ a)) (a : α) : IsOrbitMin π (ι a) ↔ IsOrbitMin ρ a := by
  unfold IsOrbitMin
  constructor
  · intro hm b hb
    exact hι.le_iff_le.mp (hm _ ((sameCycle_intertwine_iff ι π ρ h a _).mpr ⟨b, rfl, hb⟩))
  · intro hm y hy
    obtain ⟨b, rfl, hb⟩ := (sameCycle_intertwine_iff ι π ρ h a y).mp hy
    exact hι.le_iff_le.mpr (hm b hb)

theorem orbit_card_intertwine [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {ι : α → β} (hι : Function.Injective ι) (π : Perm β) (ρ : Perm α)
    (h : ∀ a, π (ι a) = ι (ρ a)) (a : α) : (orbit π (ι a)).card = (orbit ρ a).card := by
  have he : orbit π (ι a) = (orbit ρ a).map ⟨ι, hι⟩ := by
    ext y
    simp only [mem_orbit, mem_map, Function.Embedding.coeFn_mk,
      sameCycle_intertwine_iff ι π ρ h a y]
    constructor
    · rintro ⟨a', rfl, hs⟩
      exact ⟨a', hs, rfl⟩
    · rintro ⟨a', hs, rfl⟩
      exact ⟨a', rfl, hs⟩
  rw [he, card_map]

end Transport

section TargetCycle

/-- The bounded powers in the target reach exactly the orbit. -/
theorem exists_fin_pow_iff {n : ℕ} (π : Perm (Fin n)) (a b : Fin n) :
    (∃ k : Fin n, (π ^ k.val) a = b) ↔ π.SameCycle a b := by
  classical
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨(k.val : ℤ), by rw [zpow_natCast]; exact hk⟩
  · intro hs
    by_cases ha : a ∈ π.support
    · obtain ⟨i, hi, hb⟩ := hs.exists_pow_eq_of_mem_support ha
      exact ⟨⟨i, lt_of_lt_of_le hi ((card_le_univ _).trans (by simp))⟩, hb⟩
    · have hfix : π a = a := by simpa using ha
      obtain ⟨i, rfl⟩ := hs
      refine ⟨⟨0, Fin.pos a⟩, ?_⟩
      simp [zpow_apply_eq_self_of_apply_eq_self hfix]

end TargetCycle

section CycleProduct
open ThawinrakRegroup ThawinrakCycles

theorem orbit_eq_support_cycleOf {r : ℕ} (ρ : Perm (Fin r)) {a : Fin r} (ha : ρ a ≠ a) :
    orbit ρ a = (ρ.cycleOf a).support := by
  ext b
  rw [mem_orbit, mem_support_cycleOf_iff' ha]

theorem orbit_of_fixed {r : ℕ} (ρ : Perm (Fin r)) {a : Fin r} (ha : ρ a = a) :
    orbit ρ a = {a} := by
  ext b
  rw [mem_orbit, mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    exact zpow_apply_eq_self_of_apply_eq_self ha i
  · rintro rfl
    exact SameCycle.refl _ _

theorem isOrbitMin_of_fixed {r : ℕ} (ρ : Perm (Fin r)) {a : Fin r} (ha : ρ a = a) :
    IsOrbitMin ρ a := by
  intro b hb
  have : b ∈ orbit ρ a := mem_orbit.mpr hb
  rw [orbit_of_fixed ρ ha, mem_singleton] at this
  exact this ▸ le_rfl

/-- Reading each orbit at its least point gives the cycle-indexed product. -/
theorem markProd_const {r : ℕ} (ρ : Perm (Fin r)) (f : ℕ → Polynomial ℚ) :
    markProd ρ (fun _ => f) = cycleWeight f (cycleLengths ρ) := by
  classical
  rw [← prod_cycles ρ f, Fintype.prod_sum_type]
  unfold markProd
  rw [← Finset.prod_filter, ← Finset.prod_filter_mul_prod_filter_not _ (fun a => ρ a = a),
    mul_comm]
  congr 1
  · -- moving points: one least point per nontrivial cycle
    have hmem (a : Fin r) : a ∈ (univ.filter (IsOrbitMin ρ)).filter (fun a => ¬ ρ a = a) ↔
        IsOrbitMin ρ a ∧ ρ a ≠ a := by
      simp only [mem_filter, mem_univ, true_and]
    have hne (c : ↥ρ.cycleFactorsFinset) : c.val.support.Nonempty :=
      (mem_cycleFactorsFinset_iff.mp c.prop).1.nonempty_support
    refine Finset.prod_bij' (fun a ha => ⟨ρ.cycleOf a,
        cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr ((hmem a).mp ha).2)⟩)
      (fun c _ => c.val.support.min' (hne c)) (fun _ _ => mem_univ _) ?_ ?_ ?_ ?_
    · intro c _
      have hc := c.prop
      have hmin := c.val.support.min'_mem (hne c)
      have hcyc : c.val = ρ.cycleOf (c.val.support.min' (hne c)) := cycle_is_cycleOf hmin hc
      have hmove : ρ (c.val.support.min' (hne c)) ≠ c.val.support.min' (hne c) := by
        have h2 := (mem_cycleFactorsFinset_iff.mp hc).2 _ hmin
        rw [← h2]
        exact mem_support.mp hmin
      refine (hmem _).mpr ⟨fun b hb => ?_, hmove⟩
      apply min'_le
      rw [hcyc, mem_support_cycleOf_iff' hmove]
      exact hb
    · intro a ha
      have h := (hmem a).mp ha
      apply le_antisymm
      · apply min'_le
        exact (mem_support_cycleOf_iff' h.2).mpr (SameCycle.refl _ _)
      · apply le_min'
        intro b hb
        exact h.1 b ((mem_support_cycleOf_iff' h.2).mp hb)
    · intro c _
      apply Subtype.ext
      have hmin := c.val.support.min'_mem (hne c)
      exact (cycle_is_cycleOf hmin c.prop).symm
    · intro a ha
      have h := (hmem a).mp ha
      simp only [cycleSize, Sum.elim_inl, orbit_eq_support_cycleOf ρ h.2]
  · -- fixed points: each is its own least point
    rw [Finset.prod_subtype ((univ.filter (IsOrbitMin ρ)).filter (fun a => ρ a = a))
      (p := fun a => ρ a = a) ?_]
    · apply Finset.prod_congr rfl
      intro a _
      simp only [cycleSize, Sum.elim_inr, orbit_of_fixed ρ a.2, card_singleton]
    · intro a
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨isOrbitMin_of_fixed ρ h, h⟩⟩

end CycleProduct

end L4HBridge
