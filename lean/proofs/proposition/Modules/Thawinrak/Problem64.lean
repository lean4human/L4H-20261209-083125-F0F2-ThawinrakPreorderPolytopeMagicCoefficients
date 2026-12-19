import Thawinrak.Regrouping.SourceFamilies

/-
Adapted from TrureTuring, the-omega-institute/trureturing at commit
696f29eed956d53552c75b5eaf38af31f3bad616, file D5/S3/Combinatorics/Geometry/Ehrhart/Thawinrak/Problem64.lean,
licensed under the Apache License, Version 2.0. Formalizes results of Warut Thawinrak,
Preorder-Filter Polytopes (arXiv:2612.13314v1). Changes: module renamed to Thawinrak.Problem64,
dependency lines replaced by the previous module of a linear chain, the source header
and option-setting lines removed.
-/


open Finset MatrixEhrhartZeta MatrixTransportation ThawinrakLatticeCount
open scoped BigOperators Pointwise
open D5.S3.Combinatorics.Geometry.Ehrhart.ThawinrakMagicPositivity (trimmed)
open ThawinrakLatticeCount (squarefreeReindex)

namespace ThawinrakRegroup

variable {L R : Type*} [Fintype R]

/-- The polynomial side puts fillers first. The tree supplier puts them last. -/
def swapFillerCopies (y : L → ℕ) :
    Copies (fillerWeights (R := R) y) ≃ Copies (ThawinrakLatticeCount.fillerWeights (R := R) y) where
  toFun
    | ⟨.inl j, c⟩ => ⟨.inr j, c⟩
    | ⟨.inr i, c⟩ => ⟨.inl i, c⟩
  invFun
    | ⟨.inl i, c⟩ => ⟨.inr i, c⟩
    | ⟨.inr j, c⟩ => ⟨.inl j, c⟩
  left_inv := by rintro ⟨(_ | _), _⟩ <;> rfl
  right_inv := by rintro ⟨(_ | _), _⟩ <;> rfl

variable [Fintype L] [DecidableEq R]

noncomputable def squarefreeClonedEquivSupplier (N : L → Finset R) (y : L → ℕ) :
    SquarefreeClonedHall N y ≃
      ThawinrakSquarefree.SquarefreeHall
        (ThawinrakSquarefree.withFillers (cloneRel (fun i j => j ∈ N i) y)) := by
  let r (i : L) (j : R) := j ∈ N i
  let z := ThawinrakLatticeCount.fillerWeights (R := R) y
  let q (j : R) (c : Copies z) := cloneRel (ThawinrakSquarefree.withFillers r) z c j
  have h :
      (fun j c => cloneRel (fun i j => j ∈ withFillers N i) (fillerWeights y) c j) =
        fun j c => q j (swapFillerCopies y c) := by
    funext j c
    rcases c with ⟨(i | i), c⟩
    · apply propext
      change j ∈ ({i} : Finset R) ↔ i = j
      simp only [mem_singleton, eq_comm]
    · rfl
  unfold SquarefreeClonedHall
  rw [h]
  exact (squarefreeReindex (swapFillerCopies y) q (Fintype.card R)).trans
    (groupedSquarefreeDemands r y).symm

/-- All graph inputs are transported to the checked rooted-tree proof. -/
theorem squarefreeActualCount_checked : SquarefreeActualCount := by
  unfold SquarefreeActualCount
  intro L R _ _ _ _ N y
  let q := cloneRel (fun (i : L) (j : R) => j ∈ N i) y
  let _ : LinearOrder (Edge (ThawinrakSquarefree.augmented q)) :=
    LinearOrder.lift' (Finite.equivFin _) (Finite.equivFin _).injective
  exact Nat.card_congr ((capacityEquivClonedHall N y).trans
    ((ThawinrakSquarefree.hallEquivSquarefreeTrees q).trans
      ((ThawinrakSquarefree.squarefreeTreesEquivDemands q).trans
        (squarefreeClonedEquivSupplier N y).symm)))

theorem postnikov14 : Postnikov14 :=
  postnikov14_of_squarefreeClonedHall squarefreeActualCount_checked

/-- The three exact Problem 6.4 instances with the two count lemmas discharged. -/
theorem problem64_source_instances :
    (∀ (n : ℕ) (p : Fin n → Fin n → Prop) [DecidableRel p],
      (∀ i, p i i) → (∀ {i j k}, p i j → p j k → p i k) →
      Problem64For (principalRows p) Empty.elim
        (∑ i : Fin n, trimmed (univ.filter (p i)))) ∧
    (∀ (n : ℕ) (p : Fin n → Fin n → Prop) [DecidableRel p],
      (∀ i, p i i) → (∀ {i j k}, p i j → p j k → p i k) →
      ∀ v : SourceFilter p → ℕ, Problem64For (filterRows p) v
        ((∑ i : Fin n, trimmed (univ.filter (p i))) +
          ∑ J : SourceFilter p, (v J : ℝ) • trimmed J.val)) ∧
    (∀ (n : ℕ) (A : Type) [Fintype A] [DecidableEq A]
      (G : A → Finset (Fin n)) (v : A → ℕ), Problem64For (antichainRows G) v
        ((∑ a, (v a : ℝ) • trimmed (G a)) + unitCube n)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n p _ hr ht
    exact problem64_preorder p hr ht postnikov14
  · intro n p _ hr ht v
    exact problem64_preorder_filter p hr ht v postnikov14
  · intro n A _ _ G v
    exact problem64_cube_augmented G v postnikov14

end ThawinrakRegroup
