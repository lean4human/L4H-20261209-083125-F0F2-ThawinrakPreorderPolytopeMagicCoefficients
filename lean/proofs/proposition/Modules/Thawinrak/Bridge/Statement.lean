import Thawinrak.Bridge.Orbits

namespace L4HBridge

/-- A verbatim copy of the frozen proposition, stated under its own name. -/
def TargetCopy : Prop := by
  classical
  exact
    ∀ (n : ℕ) (τ : Fin n → Fin n → Prop),
      (∀ x, τ x x) → (∀ x y z, τ x y → τ y z → τ x z) →
      let isFilter := fun (J : Finset (Fin n)) =>
        J.Nonempty ∧ ∀ x y, x ∈ J → τ x y → y ∈ J
      ∀ (v : Finset (Fin n) → ℕ), (∀ J, ¬ isFilter J → v J = 0) →
        let Block := Fin n ⊕ Finset (Fin n)
        let adjacent : Block → Fin n → Prop := fun block y =>
          match block with
          | Sum.inl x => τ x y
          | Sum.inr J => y ∈ J
        let weight : Block → ℕ := fun block =>
          match block with
          | Sum.inl _ => 1
          | Sum.inr J => v J
        let totalExtra := Finset.univ.sum v
        -- Each row gives one scaled coordinate simplex. Summing rows gives the dilate.
        let ehrhartCount := fun (t : ℕ) =>
          (Finset.univ.filter fun (point : Fin n → Fin (t * (n + totalExtra) + 1)) =>
            ∃ row : Block → Fin n → ℝ,
              (∀ block y, 0 ≤ row block y) ∧
              (∀ block y, ¬ adjacent block y → row block y = 0) ∧
              (∀ block, (Finset.univ.sum (row block)) ≤ (↑(t * weight block) : ℝ)) ∧
              ∀ y, (Finset.univ.sum fun block => row block y) = (↑(point y).val : ℝ)).card
        let Owner := Fin n → Option Block
        let blockSize := fun (owner : Owner) (block : Block) =>
          (Finset.univ.filter fun (label : Fin n) => owner label = some block).card
        let principalSize := fun (owner : Owner) x => blockSize owner (Sum.inl x)
        let demand : Owner → Block → ℕ := fun owner block =>
          match block with
          | Sum.inl x => principalSize owner x - 1
          | Sum.inr J => blockSize owner (Sum.inr J)
        let hallAdmissible := fun (owner : Owner) =>
          ∀ chosen : Finset Block,
            chosen.sum (demand owner) ≤
              (Finset.univ.filter fun (y : Fin n) =>
                principalSize owner y = 0 ∧ ∃ block ∈ chosen, adjacent block y).card
        let isLeast := fun (owner : Owner) x (label : Fin n) =>
          owner label = some (Sum.inl x) ∧
            ∀ other, owner other = some (Sum.inl x) → label ≤ other
        let cycle := fun (permutation : Equiv.Perm (Fin n)) (label : Fin n) =>
          Finset.univ.filter fun (other : Fin n) =>
            ∃ power : Fin n, (permutation ^ power.val) label = other
        let objectCount := fun (i : ℕ) =>
          (Finset.univ.filter fun
            (object : Owner × (Fin n → Option (Fin n)) × Equiv.Perm (Fin n) ×
              (Fin n → Fin (n + 1)) × (Fin n → Fin (totalExtra + 1))) =>
            let (owner, distinguished, permutation, marks, colors) := object
            let reserved := fun label =>
              ∃ x, isLeast owner x label ∨ distinguished x = some label
            hallAdmissible owner ∧
              (∀ J, ¬ isFilter J → blockSize owner (Sum.inr J) = 0) ∧
              (∀ x, match distinguished x with
                | none => principalSize owner x = 0
                | some label => owner label = some (Sum.inl x) ∧ ¬ isLeast owner x label) ∧
              -- The images of the unused labels in increasing order encode their list.
              (∀ label, owner (permutation label) = owner label ∧
                (reserved label → permutation label = label)) ∧
              (∀ label,
                let members := cycle permutation label
                if (∀ other ∈ members, label ≤ other) ∧ ¬ reserved label then
                  match owner label with
                  | none => marks label = 0 ∧ colors label = 0
                  | some (Sum.inl _) => (marks label).val ≤ members.card ∧ colors label = 0
                  | some (Sum.inr J) =>
                    1 ≤ (marks label).val ∧ (marks label).val ≤ members.card ∧
                      1 ≤ (colors label).val ∧ (colors label).val ≤ v J
                else marks label = 0 ∧ colors label = 0) ∧
              (Finset.univ.filter fun (x : Fin n) => 0 < principalSize owner x).card +
                (Finset.univ.sum fun (label : Fin n) => (marks label).val) = i).card
        ∀ t : ℕ,
          n.factorial * ehrhartCount t =
            (Finset.range (n + 1)).sum fun i =>
              objectCount i * t ^ i * (1 + t) ^ (n - i)

end L4HBridge
