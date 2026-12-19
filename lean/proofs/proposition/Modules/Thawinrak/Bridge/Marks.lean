import Thawinrak.Bridge.Objects

/-
Bridge for the Lean4Human preorder-filter target of Thawinrak Problem 6.4, written for this
submission. The marks and colors of one object factor over its labels.
-/

namespace L4HBridge

open Finset Polynomial ThawinrakCycles

variable {n : ℕ}

/-- The weight of one cycle whose least label is not reserved, by the owner of the cycle. -/
noncomputable def cycW (v : Finset (Fin n) → ℕ) : Option (Blk n) → ℕ → ℚ[X]
  | none, _ => 1
  | some (Sum.inl _), s => geom s
  | some (Sum.inr J), s => auxiliaryWeight (v J) s

def MarkCaseV {T : ℕ} (v : Finset (Fin n) → ℕ) (block : Option (Blk n)) (s : ℕ)
    (a : Fin (n + 1)) (b : Fin (T + 1)) : Prop :=
  match block with
  | none => a = 0 ∧ b = 0
  | some (Sum.inl _) => a.val ≤ s ∧ b = 0
  | some (Sum.inr J) => 1 ≤ a.val ∧ a.val ≤ s ∧ 1 ≤ b.val ∧ b.val ≤ v J

def LabelOK {T : ℕ} (v : Finset (Fin n) → ℕ) (owner : Own n)
    (distinguished : Fin n → Option (Fin n)) (permutation : Equiv.Perm (Fin n)) (label : Fin n)
    (a : Fin (n + 1)) (b : Fin (T + 1)) : Prop :=
  (IsCycMin permutation label ∧ ¬ Reserved owner distinguished label →
      MarkCaseV v (owner label) (cyc permutation label).card a b) ∧
    (¬ (IsCycMin permutation label ∧ ¬ Reserved owner distinguished label) → a = 0 ∧ b = 0)

theorem markOK_iff {T : ℕ} (v : Finset (Fin n) → ℕ) (owner : Own n)
    (distinguished : Fin n → Option (Fin n)) (permutation : Equiv.Perm (Fin n))
    (marks : Fin n → Fin (n + 1)) (colors : Fin n → Fin (T + 1)) :
    MarkOK v owner distinguished permutation marks colors ↔
      ∀ label, LabelOK v owner distinguished permutation label (marks label) (colors label) := by
  refine forall_congr' fun label => ?_
  unfold LabelOK MarkCase MarkCaseV
  rcases owner label with _ | (_ | _) <;> exact Iff.rfl

noncomputable def labelW (v : Finset (Fin n) → ℕ) (owner : Own n)
    (distinguished : Fin n → Option (Fin n)) (permutation : Equiv.Perm (Fin n))
    (label : Fin n) : ℚ[X] := by
  classical
  exact if IsCycMin permutation label ∧ ¬ Reserved owner distinguished label then
    cycW v (owner label) (cyc permutation label).card else 1

theorem cyc_card_le (permutation : Equiv.Perm (Fin n)) (label : Fin n) :
    (cyc permutation label).card ≤ n := by
  simpa using Finset.card_le_univ (cyc permutation label)

private theorem sum_fin_ite_le (m s : ℕ) (hs : s ≤ m) :
    (∑ a : Fin (m + 1), if a.val ≤ s then (X : ℚ[X]) ^ a.val else 0) = geom s := by
  rw [Fin.sum_univ_eq_sum_range (fun a => if a ≤ s then (X : ℚ[X]) ^ a else 0), ← sum_filter,
    geom]
  congr 1
  ext a
  simp only [mem_filter, mem_range]
  omega

private theorem card_fin_between (T w : ℕ) (hw : w ≤ T) :
    (∑ b : Fin (T + 1), if 1 ≤ b.val ∧ b.val ≤ w then (1 : ℚ[X]) else 0) = (w : ℚ[X]) := by
  rw [Fin.sum_univ_eq_sum_range (fun b => if 1 ≤ b ∧ b ≤ w then (1 : ℚ[X]) else 0),
    sum_boole]
  have : (range (T + 1)).filter (fun b => 1 ≤ b ∧ b ≤ w) = Icc 1 w := by
    ext b
    simp only [mem_filter, mem_range, mem_Icc]
    omega
  rw [this, Nat.card_Icc]
  simp

private theorem sum_fin_ite_between (m s : ℕ) (hs : s ≤ m) :
    (∑ a : Fin (m + 1), if 1 ≤ a.val ∧ a.val ≤ s then (X : ℚ[X]) ^ a.val else 0) =
      ∑ j ∈ range s, X ^ (j + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun a => if 1 ≤ a ∧ a ≤ s then (X : ℚ[X]) ^ a else 0),
    ← sum_filter]
  have : (range (m + 1)).filter (fun a => 1 ≤ a ∧ a ≤ s) = Ico 1 (s + 1) := by
    ext a
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [this, sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel]
  exact sum_congr rfl fun j _ => by rw [add_comm]

theorem itePos {α : Type*} {c : Prop} {dc : Decidable c} (h : c) (a b : α) :
    @ite α c dc a b = a :=
  ite_eq_left_of_eq_true _ _ (eq_true h)

theorem iteNeg {α : Type*} {c : Prop} {dc : Decidable c} (h : ¬ c) (a b : α) :
    @ite α c dc a b = b :=
  ite_eq_right_of_eq_false _ _ (eq_false h)

private theorem sum_zero_zero (T : ℕ) :
    (∑ a : Fin (n + 1), ∑ b : Fin (T + 1), if a = 0 ∧ b = 0 then (X : ℚ[X]) ^ a.val else 0) =
      1 := by
  rw [sum_eq_single 0, sum_eq_single 0] <;> simp_all

private theorem sum_le_zero (T s : ℕ) (hs : s ≤ n) :
    (∑ a : Fin (n + 1), ∑ b : Fin (T + 1), if a.val ≤ s ∧ b = 0 then (X : ℚ[X]) ^ a.val else 0) =
      geom s := by
  rw [← sum_fin_ite_le n s hs]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single 0] <;> simp_all

private theorem sum_between (T s w : ℕ) (hs : s ≤ n) (hw : w ≤ T) :
    (∑ a : Fin (n + 1), ∑ b : Fin (T + 1),
      if (1 ≤ a.val ∧ a.val ≤ s) ∧ (1 ≤ b.val ∧ b.val ≤ w) then (X : ℚ[X]) ^ a.val else 0) =
      auxiliaryWeight w s := by
  rw [auxiliaryWeight, ← sum_fin_ite_between n s hs, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : 1 ≤ a.val ∧ a.val ≤ s
  · rw [itePos ha, C_eq_natCast, ← card_fin_between T w hw]
    simp only [ha, true_and, sum_mul]
    exact sum_congr rfl fun b _ => by split_ifs <;> simp
  · rw [iteNeg ha, mul_zero]
    exact sum_eq_zero fun b _ => iteNeg (fun h => ha h.1) _ _

open Classical in
theorem label_sum {T : ℕ} (v : Finset (Fin n) → ℕ) (hT : ∀ J, v J ≤ T) (owner : Own n)
    (distinguished : Fin n → Option (Fin n)) (permutation : Equiv.Perm (Fin n)) (label : Fin n) :
    (∑ p : Fin (n + 1) × Fin (T + 1),
      if LabelOK v owner distinguished permutation label p.1 p.2 then (X : ℚ[X]) ^ p.1.val
        else 0) = labelW v owner distinguished permutation label := by
  have hs := cyc_card_le permutation label
  rw [Fintype.sum_prod_type]
  unfold labelW
  by_cases hc : IsCycMin permutation label ∧ ¬ Reserved owner distinguished label
  · rw [itePos hc]
    rcases ho : owner label with _ | (x | J)
    · have hP : ∀ (a : Fin (n + 1)) (b : Fin (T + 1)),
          LabelOK v owner distinguished permutation label a b ↔ (a = 0 ∧ b = 0) := by
        intro a b
        simp only [LabelOK, ho, MarkCaseV]
        exact ⟨fun h => h.1 hc, fun h => ⟨fun _ => h, fun h' => absurd hc h'⟩⟩
      rw [sum_congr rfl fun a _ => sum_congr rfl fun b _ => if_congr (hP a b) rfl rfl]
      exact sum_zero_zero T
    · have hP : ∀ (a : Fin (n + 1)) (b : Fin (T + 1)),
          LabelOK v owner distinguished permutation label a b ↔
            (a.val ≤ (cyc permutation label).card ∧ b = 0) := by
        intro a b
        simp only [LabelOK, ho, MarkCaseV]
        exact ⟨fun h => h.1 hc, fun h => ⟨fun _ => h, fun h' => absurd hc h'⟩⟩
      rw [sum_congr rfl fun a _ => sum_congr rfl fun b _ => if_congr (hP a b) rfl rfl]
      exact sum_le_zero T _ hs
    · have hP : ∀ (a : Fin (n + 1)) (b : Fin (T + 1)),
          LabelOK v owner distinguished permutation label a b ↔
            ((1 ≤ a.val ∧ a.val ≤ (cyc permutation label).card) ∧
              (1 ≤ b.val ∧ b.val ≤ v J)) := by
        intro a b
        simp only [LabelOK, ho, MarkCaseV, and_assoc]
        exact ⟨fun h => h.1 hc, fun h => ⟨fun _ => h, fun h' => absurd hc h'⟩⟩
      rw [sum_congr rfl fun a _ => sum_congr rfl fun b _ => if_congr (hP a b) rfl rfl]
      exact sum_between T _ _ hs (hT J)
  · rw [iteNeg hc]
    have hP : ∀ (a : Fin (n + 1)) (b : Fin (T + 1)),
        LabelOK v owner distinguished permutation label a b ↔ (a = 0 ∧ b = 0) := by
      intro a b
      simp only [LabelOK]
      exact ⟨fun h => h.2 hc, fun h => ⟨fun h' => absurd h' hc, fun _ => h⟩⟩
    rw [sum_congr rfl fun a _ => sum_congr rfl fun b _ => if_congr (hP a b) rfl rfl]
    exact sum_zero_zero T

open Classical in
theorem marks_sum {T : ℕ} (v : Finset (Fin n) → ℕ) (hT : ∀ J, v J ≤ T) (owner : Own n)
    (distinguished : Fin n → Option (Fin n)) (permutation : Equiv.Perm (Fin n)) :
    (∑ m : Fin n → Fin (n + 1), ∑ c : Fin n → Fin (T + 1),
      if MarkOK v owner distinguished permutation m c then
        (X : ℚ[X]) ^ (∑ label, (m label).val) else 0) =
      ∏ label, labelW v owner distinguished permutation label := by
  calc _ = ∑ mc : Fin n → Fin (n + 1) × Fin (T + 1), ∏ label,
        (if LabelOK v owner distinguished permutation label (mc label).1 (mc label).2 then
          (X : ℚ[X]) ^ (mc label).1.val else 0) := by
        rw [← Fintype.sum_prod_type']
        refine (Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow _ _ _) _ _ (fun mc => ?_)).symm
        refine Eq.trans prod_ite_zero ?_
        have hiff : (∀ i ∈ (univ : Finset (Fin n)),
            LabelOK v owner distinguished permutation i (mc i).1 (mc i).2) ↔
            MarkOK v owner distinguished permutation (fun i => (mc i).1) (fun i => (mc i).2) := by
          rw [markOK_iff]
          simp
        split_ifs with h1 h2 h2
        · rw [prod_pow_eq_pow_sum]
          rfl
        · exact absurd (hiff.1 h1) h2
        · exact absurd (hiff.2 h2) h1
        · rfl
    _ = ∏ label, ∑ p : Fin (n + 1) × Fin (T + 1),
        (if LabelOK v owner distinguished permutation label p.1 p.2 then
          (X : ℚ[X]) ^ p.1.val else 0) :=
        (Fintype.prod_sum (fun label (p : Fin (n + 1) × Fin (T + 1)) =>
          if LabelOK v owner distinguished permutation label p.1 p.2 then
            (X : ℚ[X]) ^ p.1.val else 0)).symm
    _ = _ := prod_congr rfl fun label _ => label_sum v hT owner distinguished permutation label

end L4HBridge
