import Thawinrak.Regrouping.CycleChoices

/-
Adapted from TrureTuring, the-omega-institute/trureturing at commit
696f29eed956d53552c75b5eaf38af31f3bad616, file D5/S3/Combinatorics/Geometry/Ehrhart/Thawinrak/Regrouping/BlockChoices.lean,
licensed under the Apache License, Version 2.0. Formalizes results of Warut Thawinrak,
Preorder-Filter Polytopes (arXiv:2612.13314v1). Changes: module renamed to Thawinrak.Regrouping.BlockChoices,
dependency lines replaced by the previous module of a linear chain, the source header
and option-setting lines removed.
-/


open Equiv Equiv.Perm Finset Polynomial ThawinrakCycles
open scoped BigOperators

namespace ThawinrakRegroup

variable {P A : Type}

noncomputable def BlockChoices (r : P → ℕ) (k v : A → ℕ) (ell : ℕ) :
    (l : BlockLabel P A) → BlockPerm r k ell l → Type
  | none, _ => Unit
  | some (.inl x), σ => PrincipalChoices ((anchoredEquiv (r x)).symm σ).2
  | some (.inr j), σ => AuxiliaryChoices σ (v j)

noncomputable instance (r : P → ℕ) (k v : A → ℕ) (ell : ℕ) (l : BlockLabel P A)
    (σ : BlockPerm r k ell l) : Fintype (BlockChoices r k v ell l σ) := by
  rcases l with _ | (_ | _) <;> unfold BlockChoices <;> infer_instance

noncomputable def blockStat (r : P → ℕ) (k v : A → ℕ) (ell : ℕ) :
    (l : BlockLabel P A) → (σ : BlockPerm r k ell l) → BlockChoices r k v ell l σ → ℕ
  | none, _, _ => 0
  | some (.inl _), _, a => 1 + principalStat a
  | some (.inr _), _, a => auxiliaryStat a

theorem blockChoices_poly (r : P → ℕ) (k v : A → ℕ) (ell : ℕ) (l : BlockLabel P A)
    (σ : BlockPerm r k ell l) :
    (∑ a : BlockChoices r k v ell l σ, (X : ℚ[X]) ^ blockStat r k v ell l σ a) =
      blockWeight r k v ell l σ := by
  rcases l with _ | (x | j)
  · change (∑ _ : Unit, (X : ℚ[X]) ^ (0 : ℕ)) = 1
    simp
  · let bρ := (anchoredEquiv (r x)).symm σ
    change (∑ a : PrincipalChoices bρ.2, X ^ (1 + principalStat a)) =
      X * cycleWeight geom (remainingLengths σ)
    have h := remainingLengths_anchoredEquiv bρ.1 bρ.2
    change remainingLengths (anchoredEquiv (r x) bρ) = _ at h
    rw [(anchoredEquiv (r x)).apply_symm_apply σ] at h
    rw [h, ← principalChoices_poly, mul_sum]
    simp only [pow_add, pow_one]
  · exact auxiliaryChoices_poly (v := v j) σ

section
variable [Fintype P] [DecidableEq P] [Fintype A] [DecidableEq A]

/-- Block data before joining the actions into a permutation of the global letters. -/
abbrev BlockDecorations (r : P → ℕ) (k v : A → ℕ) (ell : ℕ) :=
  Σ σ : (∀ l, BlockPerm r k ell l), ∀ l, BlockChoices r k v ell l (σ l)

noncomputable def blockDecorationsStat (r : P → ℕ) (k v : A → ℕ) (ell : ℕ)
    (d : BlockDecorations r k v ell) : ℕ :=
  ∑ l, blockStat r k v ell l (d.1 l) (d.2 l)

theorem blockDecorations_poly (r : P → ℕ) (k v : A → ℕ) (ell : ℕ) :
    (∑ d : BlockDecorations r k v ell, (X : ℚ[X]) ^ blockDecorationsStat r k v ell d) =
      ∑ σ : (∀ l, BlockPerm r k ell l), ∏ l, blockWeight r k v ell l (σ l) := by
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro σ _
  simp_rw [← blockChoices_poly r k v ell]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro a _
  exact (Finset.prod_pow_eq_pow_sum _ _ _).symm

end
end ThawinrakRegroup
