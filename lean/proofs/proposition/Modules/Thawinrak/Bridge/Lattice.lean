import Thawinrak.Bridge.Statement

/-
Bridge for the Lean4Human preorder-filter target of Thawinrak Problem 6.4, written for this
submission. Row decompositions over an arbitrary finite index set are equivalent to Hall's
inequalities. The argument follows the Fin-indexed lemmas of the TrureTuring module
Thawinrak.Ehrhart.MagicPositivity (Apache License, Version 2.0).
-/

namespace L4HBridge

open Finset ThawinrakRegroup

section Rows
variable {ι : Type*} [Fintype ι] {n : ℕ}

theorem hall_of_rows' (G : ι → Finset (Fin n)) (w : ι → ℕ) (x : Fin n → ℕ)
    (v : ι → Fin n → ℝ) (h0 : ∀ i j, 0 ≤ v i j) (hz : ∀ i j, j ∉ G i → v i j = 0)
    (hs : ∀ i, ∑ j, v i j ≤ (w i : ℝ)) (hx : ∀ j, ∑ i, v i j = (x j : ℝ))
    (J : Finset (Fin n)) [DecidablePred (fun i => ∃ j ∈ J, j ∈ G i)] :
    ∑ j ∈ J, x j ≤ ∑ i ∈ univ.filter (fun i => ∃ j ∈ J, j ∈ G i), w i := by
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  simp_rw [← hx]
  rw [Finset.sum_comm]
  calc
    (∑ i, ∑ j ∈ J, v i j) =
        ∑ i ∈ univ.filter (fun i => ∃ j ∈ J, j ∈ G i), ∑ j ∈ J, v i j := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      split
      · rfl
      · rename_i hn
        apply Finset.sum_eq_zero
        intro j hj
        exact hz i j (fun e => hn ⟨j, hj, e⟩)
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ =>
        h0 i j).trans (hs i)

theorem rows_of_hall' [DecidableEq ι] (G : ι → Finset (Fin n)) (w : ι → ℕ) (x : Fin n → ℕ)
    (h : ∀ J : Finset (Fin n), ∑ j ∈ J, x j ≤ ∑ i ∈ univ.filter (fun i => ∃ j ∈ J, j ∈ G i), w i) :
    ∃ v : ι → Fin n → ℝ, (∀ i j, 0 ≤ v i j) ∧ (∀ i j, j ∉ G i → v i j = 0) ∧
      (∀ i, ∑ j, v i j ≤ (w i : ℝ)) ∧ ∀ j, ∑ i, v i j = (x j : ℝ) := by
  classical
  let R := Σ j : Fin n, Fin (x j)
  let L := Σ i : ι, Fin (w i)
  let T (a : R) : Finset L := univ.filter (fun b => a.1 ∈ G b.1)
  have hh (s : Finset R) : s.card ≤ (s.biUnion T).card := by
    let J := s.image (fun a => a.1)
    have hs : s ⊆ J.sigma (fun _ => univ) := by
      intro a ha
      exact mem_sigma.mpr ⟨mem_image_of_mem _ ha, mem_univ _⟩
    have ht : s.biUnion T = (univ.filter (fun i => ∃ j ∈ J, j ∈ G i)).sigma (fun _ => univ) := by
      ext a
      simp only [mem_biUnion, T, mem_filter, mem_univ, true_and, J, mem_image]
      aesop
    rw [ht]
    apply (card_le_card hs).trans
    change (J.sigma (fun _ => univ)).card ≤
      ((univ.filter (fun i => ∃ j ∈ J, j ∈ G i)).sigma (fun i => (univ : Finset (Fin (w i))))).card
    simpa only [card_sigma, card_univ, Fintype.card_fin] using h J
  obtain ⟨f, hf, hfg⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' T).mp hh
  let used (i : ι) : Finset R := univ.filter (fun a => (f a).1 = i)
  let A (i : ι) (j : Fin n) : ℕ := ((used i).filter (fun a => a.1 = j)).card
  refine ⟨fun i j => A i j, fun i j => Nat.cast_nonneg _, ?_, ?_, ?_⟩
  · intro i j hj
    have hempty : (used i).filter (fun a => a.1 = j) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      simp only [mem_filter, mem_univ, true_and, used] at ha
      have hga := (mem_filter.mp (hfg a)).2
      exact hj (ha.2 ▸ ha.1 ▸ hga)
    simp [A, hempty]
  · intro i
    change (∑ j, (A i j : ℝ)) ≤ (w i : ℝ)
    rw [← Nat.cast_sum]
    exact_mod_cast (show ∑ j, A i j ≤ w i from by
      simp only [A, sum_card_fiberwise_eq_card_filter, mem_univ]
      have hsub : (used i).image f ⊆ ({i} : Finset ι).sigma (fun _ => univ) := by
        intro a ha
        obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
        exact mem_sigma.mpr ⟨mem_singleton.mpr ((mem_filter.mp hb).2), mem_univ _⟩
      have hcard := card_le_card hsub
      rw [card_image_of_injective _ hf] at hcard
      change (used i).card ≤ (({i} : Finset ι).sigma (fun k => (univ : Finset (Fin (w k))))).card
        at hcard
      simpa [card_sigma] using hcard)
  · intro j
    simp only [← Nat.cast_sum, Nat.cast_inj]
    have hm (i : ι) :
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

end Rows

section Filters
variable {n : ℕ}

theorem mem_filterRows_inl (τ : Fin n → Fin n → Prop) (x j : Fin n) :
    j ∈ filterRows τ (.inl x) ↔ τ x j := by
  classical
  simp [filterRows, preorderRows]

theorem mem_filterRows_inr (τ : Fin n → Fin n → Prop) (F : SourceFilter τ) (j : Fin n) :
    j ∈ filterRows τ (.inr F) ↔ j ∈ F.val := by
  classical
  simp [filterRows, preorderRows]

/-- Sums over all subsets that vanish off the filters are sums over `SourceFilter`. -/
theorem sum_sourceFilter {M : Type*} [AddCommMonoid M] (τ : Fin n → Fin n → Prop)
    (g : Finset (Fin n) → M)
    (hg : ∀ K, ¬ (K.Nonempty ∧ ∀ x y, x ∈ K → τ x y → y ∈ K) → g K = 0) :
    ∑ F : SourceFilter τ, g F.val = ∑ K, g K := by
  classical
  rw [← Finset.sum_subtype (univ.filter fun K : Finset (Fin n) =>
      K.Nonempty ∧ ∀ i ∈ K, ∀ j, τ i j → j ∈ K) (fun K => by simp) g]
  apply Finset.sum_filter_of_ne
  intro K _ hK
  by_contra hn
  exact hK (hg K (fun h => hn ⟨h.1, fun i hi j hij => h.2 i j hi hij⟩))

end Filters

section Count
variable {n : ℕ}

theorem capacity_iff_blockHall (τ : Fin n → Fin n → Prop) (v : Finset (Fin n) → ℕ)
    (hv : ∀ J, ¬ (J.Nonempty ∧ ∀ x y, x ∈ J → τ x y → y ∈ J) → v J = 0)
    (adj : Fin n ⊕ Finset (Fin n) → Fin n → Prop)
    (hadj1 : ∀ x y, adj (.inl x) y ↔ τ x y) (hadj2 : ∀ J y, adj (.inr J) y ↔ y ∈ J)
    (wt : Fin n ⊕ Finset (Fin n) → ℕ) (hw1 : ∀ x, wt (.inl x) = 1) (hw2 : ∀ J, wt (.inr J) = v J)
    (t : ℕ) (x : Fin n → ℕ) [DecidableRel adj] :
    Capacity (filterRows τ) (dilatedWeights (fun F : SourceFilter τ => v F.val) t) x ↔
      ∀ J : Finset (Fin n), ∑ j ∈ J, x j ≤
        ∑ b ∈ univ.filter (fun b => ∃ j ∈ J, j ∈ univ.filter (adj b)), t * wt b := by
  classical
  unfold Capacity
  apply forall_congr'
  intro J
  apply Iff.of_eq
  congr 1
  rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro y _
    simp only [mem_filterRows_inl, mem_filter, mem_univ, true_and, hadj1, hw1, dilatedWeights,
      Sum.elim_inl, mul_one]
  · rw [← sum_sourceFilter τ (fun K => if ∃ j ∈ J, j ∈ univ.filter (adj (.inr K)) then
        t * wt (.inr K) else 0)]
    · apply Finset.sum_congr rfl
      intro F _
      simp only [mem_filterRows_inr, mem_filter, mem_univ, true_and, hadj2, hw2, dilatedWeights,
        Sum.elim_inr, mul_comm]
    · intro K hK
      simp [hw2, hv K hK]

theorem capacity_bound (τ : Fin n → Fin n → Prop) (v : Finset (Fin n) → ℕ)
    (hv : ∀ J, ¬ (J.Nonempty ∧ ∀ x y, x ∈ J → τ x y → y ∈ J) → v J = 0)
    (t : ℕ) (x : Fin n → ℕ)
    (hx : Capacity (filterRows τ) (dilatedWeights (fun F : SourceFilter τ => v F.val) t) x)
    (j : Fin n) : x j ≤ t * (n + univ.sum v) := by
  classical
  have h := hx {j}
  rw [sum_singleton] at h
  refine h.trans ((Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => Nat.zero_le _)).trans (le_of_eq ?_))
  rw [Fintype.sum_sum_type]
  simp only [dilatedWeights, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul]
  rw [sum_sourceFilter τ (fun K => v K * t) (fun K hK => by simp [hv K hK]), ← Finset.sum_mul]
  ring

/-- The target's lattice count is the TrureTuring count of Hall-feasible points. -/
theorem lattice_count (τ : Fin n → Fin n → Prop) (v : Finset (Fin n) → ℕ)
    (hv : ∀ J, ¬ (J.Nonempty ∧ ∀ x y, x ∈ J → τ x y → y ∈ J) → v J = 0)
    (adj : Fin n ⊕ Finset (Fin n) → Fin n → Prop)
    (hadj1 : ∀ x y, adj (.inl x) y ↔ τ x y) (hadj2 : ∀ J y, adj (.inr J) y ↔ y ∈ J)
    (wt : Fin n ⊕ Finset (Fin n) → ℕ) (hw1 : ∀ x, wt (.inl x) = 1) (hw2 : ∀ J, wt (.inr J) = v J)
    (t : ℕ) {d : DecidablePred fun (point : Fin n → Fin (t * (n + univ.sum v) + 1)) =>
      ∃ row : Fin n ⊕ Finset (Fin n) → Fin n → ℝ,
        (∀ b y, 0 ≤ row b y) ∧ (∀ b y, ¬ adj b y → row b y = 0) ∧
        (∀ b, (univ.sum (row b)) ≤ (↑(t * wt b) : ℝ)) ∧
        ∀ y, (univ.sum fun b => row b y) = (↑(point y).val : ℝ)} :
    (univ.filter fun (point : Fin n → Fin (t * (n + univ.sum v) + 1)) =>
      ∃ row : Fin n ⊕ Finset (Fin n) → Fin n → ℝ,
        (∀ b y, 0 ≤ row b y) ∧ (∀ b y, ¬ adj b y → row b y = 0) ∧
        (∀ b, (univ.sum (row b)) ≤ (↑(t * wt b) : ℝ)) ∧
        ∀ y, (univ.sum fun b => row b y) = (↑(point y).val : ℝ)).card =
      Nat.card {x : Fin n → ℕ //
        Capacity (filterRows τ) (dilatedWeights (fun F : SourceFilter τ => v F.val) t) x} := by
  classical
  let G : Fin n ⊕ Finset (Fin n) → Finset (Fin n) := fun b => univ.filter (adj b)
  have hrows (x : Fin n → ℕ) :
      (∃ row : Fin n ⊕ Finset (Fin n) → Fin n → ℝ,
        (∀ b y, 0 ≤ row b y) ∧ (∀ b y, ¬ adj b y → row b y = 0) ∧
        (∀ b, (univ.sum (row b)) ≤ (↑(t * wt b) : ℝ)) ∧
        ∀ y, (univ.sum fun b => row b y) = (x y : ℝ)) ↔
      Capacity (filterRows τ) (dilatedWeights (fun F : SourceFilter τ => v F.val) t) x := by
    rw [capacity_iff_blockHall τ v hv adj hadj1 hadj2 wt hw1 hw2 t x]
    constructor
    · rintro ⟨row, h0, hz, hs, hx⟩ J
      exact hall_of_rows' G (fun b => t * wt b) x row h0
        (fun b y hy => hz b y (fun h => hy (by simpa [G] using h))) hs hx J
    · intro h
      obtain ⟨row, h0, hz, hs, hx⟩ := rows_of_hall' G (fun b => t * wt b) x h
      exact ⟨row, h0, fun b y hy => hz b y (by simpa [G] using hy), hs, hx⟩
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun pt => ⟨fun j => (pt.1 j).val, (hrows _).mp pt.2⟩
      invFun := fun x => ⟨fun j => ⟨x.1 j, Nat.lt_succ_of_le (capacity_bound τ v hv t x.1 x.2 j)⟩,
        (hrows _).mpr x.2⟩
      left_inv := fun pt => Subtype.ext (funext fun j => Fin.ext rfl)
      right_inv := fun x => rfl }

end Count

end L4HBridge
