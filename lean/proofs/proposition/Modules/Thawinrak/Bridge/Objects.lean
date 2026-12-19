import Thawinrak.Bridge.Lattice

/-
Bridge for the Lean4Human preorder-filter target of Thawinrak Problem 6.4, written for this
submission. Named copies of the local definitions in the frozen object count.
-/

namespace L4HBridge

open Finset

variable {n : ℕ}

abbrev Blk (n : ℕ) := Fin n ⊕ Finset (Fin n)
abbrev Own (n : ℕ) := Fin n → Option (Blk n)

def adjB (τ : Fin n → Fin n → Prop) : Blk n → Fin n → Prop := fun block y =>
  match block with
  | Sum.inl x => τ x y
  | Sum.inr J => y ∈ J

noncomputable def bSize (owner : Own n) (block : Blk n) : ℕ := by
  classical
  exact (Finset.univ.filter fun (label : Fin n) => owner label = some block).card

noncomputable def pSize (owner : Own n) (x : Fin n) : ℕ := bSize owner (Sum.inl x)

noncomputable def demandB (owner : Own n) : Blk n → ℕ := fun block =>
  match block with
  | Sum.inl x => pSize owner x - 1
  | Sum.inr J => bSize owner (Sum.inr J)

def HallAd (τ : Fin n → Fin n → Prop) (owner : Own n) : Prop := by
  classical
  exact ∀ chosen : Finset (Blk n),
    chosen.sum (demandB owner) ≤
      (Finset.univ.filter fun (y : Fin n) =>
        pSize owner y = 0 ∧ ∃ block ∈ chosen, adjB τ block y).card

def IsLeastL (owner : Own n) (x label : Fin n) : Prop :=
  owner label = some (Sum.inl x) ∧ ∀ other, owner other = some (Sum.inl x) → label ≤ other

noncomputable def cyc (permutation : Equiv.Perm (Fin n)) (label : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun (other : Fin n) =>
    ∃ power : Fin n, (permutation ^ power.val) label = other

def IsFilterT (τ : Fin n → Fin n → Prop) (J : Finset (Fin n)) : Prop :=
  J.Nonempty ∧ ∀ x y, x ∈ J → τ x y → y ∈ J

def wtB (v : Finset (Fin n) → ℕ) : Blk n → ℕ := fun block =>
  match block with
  | Sum.inl _ => 1
  | Sum.inr J => v J

def Reserved (owner : Own n) (distinguished : Fin n → Option (Fin n)) (label : Fin n) : Prop :=
  ∃ x, IsLeastL owner x label ∨ distinguished x = some label

def DistOK (owner : Own n) (distinguished : Fin n → Option (Fin n)) : Prop :=
  ∀ x, match distinguished x with
    | none => pSize owner x = 0
    | some label => owner label = some (Sum.inl x) ∧ ¬ IsLeastL owner x label

def PermOK (owner : Own n) (distinguished : Fin n → Option (Fin n))
    (permutation : Equiv.Perm (Fin n)) : Prop :=
  ∀ label, owner (permutation label) = owner label ∧
    (Reserved owner distinguished label → permutation label = label)

def MarkCase {T : ℕ} (v : Finset (Fin n) → ℕ) (owner : Own n) (permutation : Equiv.Perm (Fin n))
    (marks : Fin n → Fin (n + 1)) (colors : Fin n → Fin (T + 1)) (label : Fin n) : Prop :=
  match owner label with
  | none => marks label = 0 ∧ colors label = 0
  | some (Sum.inl _) => (marks label).val ≤ (cyc permutation label).card ∧ colors label = 0
  | some (Sum.inr J) =>
    1 ≤ (marks label).val ∧ (marks label).val ≤ (cyc permutation label).card ∧
      1 ≤ (colors label).val ∧ (colors label).val ≤ v J

def IsCycMin (permutation : Equiv.Perm (Fin n)) (label : Fin n) : Prop :=
  ∀ other ∈ cyc permutation label, label ≤ other

def MarkOK {T : ℕ} (v : Finset (Fin n) → ℕ) (owner : Own n)
    (distinguished : Fin n → Option (Fin n)) (permutation : Equiv.Perm (Fin n))
    (marks : Fin n → Fin (n + 1)) (colors : Fin n → Fin (T + 1)) : Prop :=
  ∀ label,
    (IsCycMin permutation label ∧ ¬ Reserved owner distinguished label →
      MarkCase v owner permutation marks colors label) ∧
    (¬ (IsCycMin permutation label ∧ ¬ Reserved owner distinguished label) →
      marks label = 0 ∧ colors label = 0)

noncomputable def stat (owner : Own n) (marks : Fin n → Fin (n + 1)) : ℕ := by
  classical
  exact (Finset.univ.filter fun (x : Fin n) => 0 < pSize owner x).card +
    (Finset.univ.sum fun (label : Fin n) => (marks label).val)

abbrev Obj (n T : ℕ) :=
  Own n × (Fin n → Option (Fin n)) × Equiv.Perm (Fin n) × (Fin n → Fin (n + 1)) × (Fin n → Fin (T + 1))

def Valid (τ : Fin n → Fin n → Prop) (v : Finset (Fin n) → ℕ) {T : ℕ} (object : Obj n T) : Prop :=
  HallAd τ object.1 ∧ (∀ J, ¬ IsFilterT τ J → bSize object.1 (Sum.inr J) = 0) ∧
    DistOK object.1 object.2.1 ∧ PermOK object.1 object.2.1 object.2.2.1 ∧
    MarkOK v object.1 object.2.1 object.2.2.1 object.2.2.2.1 object.2.2.2.2

noncomputable def ehrCount (τ : Fin n → Fin n → Prop) (v : Finset (Fin n) → ℕ) (t : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun (point : Fin n → Fin (t * (n + Finset.univ.sum v) + 1)) =>
    ∃ row : Blk n → Fin n → ℝ,
      (∀ block y, 0 ≤ row block y) ∧
      (∀ block y, ¬ adjB τ block y → row block y = 0) ∧
      (∀ block, (Finset.univ.sum (row block)) ≤ (↑(t * wtB v block) : ℝ)) ∧
      ∀ y, (Finset.univ.sum fun block => row block y) = (↑(point y).val : ℝ)).card

open Classical in
/-- The frozen statement, with its two counts written through named definitions. -/
theorem targetCopy_of (h : ∀ (n : ℕ) (τ : Fin n → Fin n → Prop),
    (∀ x, τ x x) → (∀ x y z, τ x y → τ y z → τ x z) →
    ∀ (v : Finset (Fin n) → ℕ), (∀ J, ¬ IsFilterT τ J → v J = 0) →
    ∀ t : ℕ, n.factorial * ehrCount τ v t =
      (Finset.range (n + 1)).sum fun i =>
        (Finset.univ.filter fun object : Obj n (Finset.univ.sum v) =>
          Valid τ v object ∧ stat object.1 object.2.2.2.1 = i).card * t ^ i * (1 + t) ^ (n - i)) :
    TargetCopy := by
  intro n τ hr ht isFilter v hv Block adjacent weight totalExtra ehrhartCount Owner blockSize
    principalSize demand hallAdmissible isLeast cycle objectCount t
  have e1 : ehrhartCount t = ehrCount τ v t := by
    simp only [ehrhartCount, ehrCount]
    congr 1
  have e2 : ∀ i, objectCount i = (Finset.univ.filter fun object : Obj n (Finset.univ.sum v) =>
      Valid τ v object ∧ stat object.1 object.2.2.2.1 = i).card := by
    intro i
    simp only [objectCount]
    congr 1
    apply Finset.filter_congr
    rintro ⟨o, d, π, m, c⟩ _
    simp only [Valid, stat, MarkOK, and_assoc]
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_)))
    refine and_congr ?_ Iff.rfl
    refine forall_congr' fun label => ?_
    by_cases hc : IsCycMin π label ∧ ¬ Reserved o d label
    · have hc' : (∀ other ∈ cycle π label, label ≤ other) ∧
          ¬ ∃ x, isLeast o x label ∨ d x = some label := hc
      rw [ite_eq_left_of_eq_true _ _ (eq_true hc')]
      exact ⟨fun h1 => ⟨fun _ => h1, fun h2 => absurd hc h2⟩, fun h1 => h1.1 hc⟩
    · have hc' : ¬ ((∀ other ∈ cycle π label, label ≤ other) ∧
          ¬ ∃ x, isLeast o x label ∨ d x = some label) := hc
      rw [ite_eq_right_of_eq_false _ _ (eq_false hc')]
      exact ⟨fun h1 => ⟨fun h2 => absurd h2 hc, fun _ => h1⟩, fun h1 => h1.2 hc⟩
  rw [e1]
  simp only [e2]
  exact h n τ hr ht v hv t

end L4HBridge
