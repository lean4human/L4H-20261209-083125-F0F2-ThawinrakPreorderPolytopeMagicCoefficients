import Mathlib.Analysis.Convex.Combination
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Choose.Sum
import Thawinrak.EhrhartZeta.MatrixDuality

/-
Adapted from TrureTuring, the-omega-institute/trureturing at commit
696f29eed956d53552c75b5eaf38af31f3bad616, file D5/S3/Combinatorics/Geometry/Ehrhart/ThawinrakMagicPositivity.lean,
licensed under the Apache License, Version 2.0. Formalizes results of Warut Thawinrak,
Preorder-Filter Polytopes (arXiv:2612.13314v1). Changes: module renamed to Thawinrak.Ehrhart.MagicPositivity,
dependency lines replaced by the previous module of a linear chain, the source header
and option-setting lines removed. The part of the file after the positivity results, which
only concerns a separate counterexample, was omitted.
-/


namespace D5.S3.Combinatorics.Geometry.Ehrhart.ThawinrakMagicPositivity

open Finset
open SimplexHeightGroup (ehrhart)
open scoped BigOperators Pointwise

/-- A coordinate simplex with its zero vertex included. -/
def trimmed {n : ℕ} (I : Finset (Fin n)) : Set (Fin n → ℝ) :=
  convexHull ℝ (insert 0 ((fun j => Pi.single j (1 : ℝ)) '' (I : Set (Fin n))))

/-- The actual Minkowski sum in the source. -/
noncomputable def polytope {m n : ℕ} (G : Fin m → Finset (Fin n)) (w : Fin m → ℕ) :
    Set (Fin n → ℝ) := ∑ i, (w i : ℝ) • trimmed (G i)

def budget {n : ℕ} (I : Finset (Fin n)) (c : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ j, 0 ≤ x j) ∧ (∀ j ∉ I, x j = 0) ∧ ∑ j, x j ≤ c}

theorem budget_one {n : ℕ} (I : Finset (Fin n)) : trimmed I = budget I 1 := by
  apply Set.Subset.antisymm
  · apply convexHull_min
    · intro x hx
      rcases hx with rfl | ⟨j, hj, rfl⟩
      · simp [budget]
      · change (∀ k, 0 ≤ (Pi.single j (1 : ℝ) : Fin n → ℝ) k) ∧
          (∀ k ∉ I, (Pi.single j (1 : ℝ) : Fin n → ℝ) k = 0) ∧
          ∑ k, (Pi.single j (1 : ℝ) : Fin n → ℝ) k ≤ 1
        refine ⟨fun k => ?_, fun k hk => ?_, by simp⟩
        · simp [Pi.single_apply]
          split <;> norm_num
        · have hne : k ≠ j := fun e => hk (e.symm ▸ hj)
          simp [hne]
    · apply convex_iff_add_mem.mpr
      intro x hx y hy a b ha hb hab
      obtain ⟨hx₀, hxI, hx₁⟩ := hx
      obtain ⟨hy₀, hyI, hy₁⟩ := hy
      refine ⟨fun j => ?_, fun j hj => ?_, ?_⟩
      · change 0 ≤ a * x j + b * y j
        exact add_nonneg (mul_nonneg ha (hx₀ j)) (mul_nonneg hb (hy₀ j))
      · change a * x j + b * y j = 0
        simp [hxI j hj, hyI j hj]
      · change ∑ j, (a * x j + b * y j) ≤ 1
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        exact (add_le_add (mul_le_of_le_one_right ha hx₁)
          (mul_le_of_le_one_right hb hy₁)).trans hab.le
  · intro x hx
    obtain ⟨hx₀, hxI, hx₁⟩ := hx
    let v : Option (Fin n) → Fin n → ℝ
      | none => 0
      | some j => if j ∈ I then Pi.single j 1 else 0
    let a : Option (Fin n) → ℝ
      | none => 1 - ∑ j, x j
      | some j => x j
    apply mem_convexHull_of_exists_fintype a v
    · intro j
      cases j with
      | none => exact sub_nonneg.mpr hx₁
      | some j => exact hx₀ j
    · rw [Fintype.sum_option]
      change 1 - (∑ j, x j) + (∑ j, x j) = 1
      ring
    · intro j
      cases j with
      | none => exact Set.mem_insert _ _
      | some j =>
        change (if j ∈ I then _ else _) ∈ _
        split
        · exact Set.mem_insert_of_mem _ ⟨j, ‹j ∈ I›, rfl⟩
        · exact Set.mem_insert _ _
    · ext k
      rw [Fintype.sum_option]
      simp only [a, v, smul_zero, zero_add, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single k]
      · by_cases h : k ∈ I <;> simp [h, hxI]
      · intro j _ hj
        by_cases h : j ∈ I <;> simp [h, Pi.single_eq_of_ne hj.symm]
      · simp

private theorem mem_scaled_trimmed {n : ℕ} (I : Finset (Fin n)) {c : ℝ} (hc : 0 ≤ c)
    (x : Fin n → ℝ) : x ∈ c • trimmed I ↔ x ∈ budget I c := by
  rw [budget_one]
  constructor
  · rintro ⟨v, ⟨hv₀, hvI, hv₁⟩, rfl⟩
    refine ⟨fun j => mul_nonneg hc (hv₀ j), fun j hj => ?_, ?_⟩
    · change c * v j = 0
      simp [hvI j hj]
    · change ∑ j, c * v j ≤ c
      rw [← mul_sum]
      exact mul_le_of_le_one_right hc hv₁
  · rintro ⟨hx₀, hxI, hx₁⟩
    rcases hc.eq_or_lt with rfl | hpos
    · have hz : x = 0 := by
        ext j
        change x j = 0
        exact le_antisymm ((single_le_sum (fun i _ => hx₀ i) (mem_univ j)).trans hx₁)
          (hx₀ j)
      subst x
      exact ⟨0, by simp [budget], by simp⟩
    · refine ⟨fun j => x j / c, ⟨fun j => div_nonneg (hx₀ j) hc, fun j hj => ?_, ?_⟩, ?_⟩
      · simp [hxI j hj]
      · simp only [← Finset.sum_div]
        exact (div_le_one hpos).mpr hx₁
      · ext j
        change c * (x j / c) = x j
        field_simp

def incident {m n : ℕ} (G : Fin m → Finset (Fin n)) (J : Finset (Fin n)) :
    Finset (Fin m) := univ.filter (fun i => ∃ j ∈ J, j ∈ G i)

def hall {m n : ℕ} (G : Fin m → Finset (Fin n)) (w : Fin m → ℕ)
    (x : Fin n → ℕ) : Prop :=
  ∀ J : Finset (Fin n), ∑ j ∈ J, x j ≤ ∑ i ∈ incident G J, w i

private theorem hall_of_rows {m n : ℕ} (G : Fin m → Finset (Fin n)) (w : Fin m → ℕ)
    (x : Fin n → ℕ) (v : Fin m → Fin n → ℝ)
    (hv : ∀ i, v i ∈ budget (G i) (w i))
    (hx : ∑ i, v i = fun j => (x j : ℝ)) : hall G w x := by
  intro J
  have hcoord (j : Fin n) : ∑ i, v i j = (x j : ℝ) := by
    simpa only [Finset.sum_apply] using congrFun hx j
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  simp_rw [← hcoord]
  rw [Finset.sum_comm]
  calc
    (∑ i, ∑ j ∈ J, v i j) =
        ∑ i ∈ incident G J, ∑ j ∈ J, v i j := by
      rw [incident, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      split
      · rfl
      · rename_i hn
        apply Finset.sum_eq_zero
        intro j hj
        exact (hv i).2.1 j (fun e => hn ⟨j, hj, e⟩)
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ =>
        (hv i).1 j).trans (hv i).2.2

private theorem rows_of_hall {m n : ℕ} (G : Fin m → Finset (Fin n)) (w : Fin m → ℕ)
    (x : Fin n → ℕ) (h : hall G w x) :
    ∃ v : Fin m → Fin n → ℝ,
      (∀ i, v i ∈ budget (G i) (w i)) ∧ ∑ i, v i = fun j => (x j : ℝ) := by
  classical
  let R := Σ j : Fin n, Fin (x j)
  let L := Σ i : Fin m, Fin (w i)
  let T (a : R) : Finset L := univ.filter (fun b => a.1 ∈ G b.1)
  have hh (s : Finset R) : s.card ≤ (s.biUnion T).card := by
    let J := s.image (fun a => a.1)
    have hs : s ⊆ J.sigma (fun _ => univ) := by
      intro a ha
      exact mem_sigma.mpr ⟨mem_image_of_mem _ ha, mem_univ _⟩
    have ht : s.biUnion T = (incident G J).sigma (fun _ => univ) := by
      ext a
      simp only [mem_biUnion, T, mem_filter, mem_univ, true_and,
        incident, J, mem_image]
      aesop
    rw [ht]
    apply (card_le_card hs).trans
    change (J.sigma (fun _ => univ)).card ≤ ((incident G J).sigma (fun _ => univ)).card
    simpa only [card_sigma, card_univ, Fintype.card_fin] using h J
  obtain ⟨f, hf, hfg⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' T).mp hh
  let used (i : Fin m) : Finset R := univ.filter (fun a => (f a).1 = i)
  let A (i : Fin m) (j : Fin n) : ℕ := ((used i).filter (fun a => a.1 = j)).card
  refine ⟨fun i j => A i j, fun i => ⟨fun j => Nat.cast_nonneg _, ?_, ?_⟩, ?_⟩
  · intro j hj
    have hempty : (used i).filter (fun a => a.1 = j) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      simp only [mem_filter, mem_univ, true_and, used] at ha
      have hga := (mem_filter.mp (hfg a)).2
      exact hj (ha.2 ▸ ha.1 ▸ hga)
    simp [A, hempty]
  · change (∑ j, (A i j : ℝ)) ≤ (w i : ℝ)
    rw [← Nat.cast_sum]
    exact_mod_cast (show ∑ j, A i j ≤ w i from by
      simp only [A, sum_card_fiberwise_eq_card_filter, mem_univ]
      have hsub : (used i).image f ⊆ ({i} : Finset (Fin m)).sigma (fun _ => univ) := by
        intro a ha
        obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
        exact mem_sigma.mpr ⟨mem_singleton.mpr ((mem_filter.mp hb).2), mem_univ _⟩
      have hcard := card_le_card hsub
      rw [card_image_of_injective _ hf] at hcard
      change (used i).card ≤ (({i} : Finset (Fin m)).sigma (fun k => (univ : Finset (Fin (w k))))).card at hcard
      simpa [card_sigma] using hcard)
  · ext j
    simp only [Finset.sum_apply, ← Nat.cast_sum, Nat.cast_inj]
    have hm (i : Fin m) :
        (used i).filter (fun a => a.1 = j) =
          (univ.filter (fun a : R => a.1 = j)).filter (fun a => (f a).1 = i) := by
      ext a
      simp [used, and_comm]
    simp only [A, hm, sum_card_fiberwise_eq_card_filter, mem_univ]
    have he : (univ.filter (fun a : R => a.1 = j)) =
        ({j} : Finset (Fin n)).sigma (fun _ => univ) := by
      ext a
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => mem_sigma.mpr ⟨mem_singleton.mpr h, mem_univ _⟩,
        fun h => mem_singleton.mp (mem_sigma.mp h).1⟩
    rw [he, Finset.filter_true]
    change (({j} : Finset (Fin n)).sigma (fun k => (univ : Finset (Fin (x k))))).card = x j
    simp [card_sigma]

private theorem mem_polytope_rows {m n : ℕ} (G : Fin m → Finset (Fin n))
    (w : Fin m → ℕ) (x : Fin n → ℝ) :
    x ∈ polytope G w ↔ ∃ v : Fin m → Fin n → ℝ,
      (∀ i, v i ∈ budget (G i) (w i)) ∧ ∑ i, v i = x := by
  rw [polytope, Set.mem_fintype_sum]
  simp_rw [mem_scaled_trimmed _ (Nat.cast_nonneg _), exists_prop]

private theorem mem_polytope_iff_hall {m n : ℕ} (G : Fin m → Finset (Fin n))
    (w : Fin m → ℕ) (x : Fin n → ℕ) :
    (fun j => (x j : ℝ)) ∈ polytope G w ↔ hall G w x := by
  rw [mem_polytope_rows]
  exact ⟨fun ⟨v, hv, hx⟩ => hall_of_rows G w x v hv hx, rows_of_hall G w x⟩

theorem dilate_polytope {m n : ℕ} (G : Fin m → Finset (Fin n))
    (w : Fin m → ℕ) (t : ℕ) :
    (t : ℝ) • polytope G w = polytope G (fun i => t * w i) := by
  let f : (Fin n → ℝ) →+ (Fin n → ℝ) :=
    { toFun := fun x => (t : ℝ) • x
      map_zero' := smul_zero _
      map_add' := smul_add _ }
  change (f : (Fin n → ℝ) → (Fin n → ℝ)) '' (∑ i, (w i : ℝ) • trimmed (G i)) =
    polytope G (fun i => t * w i)
  rw [Set.image_finsetSum]
  simp only [polytope, Nat.cast_mul]
  apply Finset.sum_congr rfl
  intro i _
  change (t : ℝ) • ((w i : ℝ) • trimmed (G i)) = _
  rw [smul_smul]

theorem ehrhart_eq_card_hall {m n : ℕ} (G : Fin m → Finset (Fin n))
    (w : Fin m → ℕ) (t : ℕ) :
    ehrhart (polytope G w) t =
      Nat.card {x : Fin n → ℕ // hall G (fun i => t * w i) x} := by
  change Nat.card {z : Fin n → ℤ // (fun j => (z j : ℝ)) ∈ (t : ℝ) • polytope G w} = _
  rw [dilate_polytope]
  have hnonneg (z : Fin n → ℤ)
      (hz : (fun j => (z j : ℝ)) ∈ polytope G (fun i => t * w i)) (j : Fin n) : 0 ≤ z j := by
    obtain ⟨v, hv, he⟩ := (mem_polytope_rows _ _ _).mp hz
    have h := congrFun he j
    rw [Finset.sum_apply] at h
    exact_mod_cast (show 0 ≤ (z j : ℝ) from h ▸ Finset.sum_nonneg (fun i _ => (hv i).1 j))
  apply Nat.card_congr
  refine
    { toFun := fun z => ⟨fun j => (z.1 j).toNat, ?_⟩
      invFun := fun x => ⟨fun j => (x.1 j : ℤ), ?_⟩
      left_inv := fun z => Subtype.ext (funext fun j => Int.toNat_of_nonneg (hnonneg z.1 z.2 j))
      right_inv := fun x => Subtype.ext (funext fun j => Int.toNat_natCast (x.1 j)) }
  · apply (mem_polytope_iff_hall _ _ _).mp
    have he : (fun j => ((z.1 j).toNat : ℝ)) = fun j => (z.1 j : ℝ) := by
      funext j
      exact_mod_cast Int.toNat_of_nonneg (hnonneg z.1 z.2 j)
    rw [he]
    exact z.2
  · simpa only [Int.cast_natCast] using (mem_polytope_iff_hall _ _ _).mpr x.2

end D5.S3.Combinatorics.Geometry.Ehrhart.ThawinrakMagicPositivity
