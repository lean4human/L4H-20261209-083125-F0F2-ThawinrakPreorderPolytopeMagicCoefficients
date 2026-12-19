import Thawinrak.Bridge.Reindex

/-
Bridge for the Lean4Human preorder-filter target of Thawinrak Problem 6.4, written for this
submission. The generating polynomial of the frozen objects is the TrureTuring decoration sum.
-/

namespace L4HBridge

open Finset Polynomial Equiv Equiv.Perm ThawinrakCycles ThawinrakRegroup

section Assembly
variable {n : ℕ} {τ : Fin n → Fin n → Prop}

open Classical in
/-- The generating polynomial of the choices left once the owner is fixed. -/
noncomputable def sOwn (v : Finset (Fin n) → ℕ) (o : Own n) : ℚ[X] :=
  ∑ d : Fin n → Option (Fin n), ∑ π : Perm (Fin n),
    if DistOK o d ∧ PermOK o d π then ∏ y, labelW v o d π y else 0

theorem sOwn_ownerOf (v : Finset (Fin n) → ℕ) {H : Finset (Fin n)} {r : Inside H → ℕ}
    {k : SourceFilter τ → ℕ} {ell : ℕ} (a : Asg H τ r k ell n) :
    (X : ℚ[X]) ^ H.card * sOwn v (ownerOf a) =
      ∏ l, ∑ σ : BlockPerm r k ell l, blockWeight r k (fun j => v j.val) ell l σ := by
  rw [sOwn, owner_sum v a, owner_tt v a]

theorem distOK_false {o : Own n} {x : Fin n} (hx : pSize o x = 1) (d : Fin n → Option (Fin n)) :
    ¬ DistOK o d := by
  classical
  intro hd
  have hdx := hd x
  rcases hdo : d x with _ | label
  · rw [hdo] at hdx
    change pSize o x = 0 at hdx
    omega
  · rw [hdo] at hdx
    obtain ⟨ho, hnl⟩ := hdx
    refine hnl ⟨ho, fun other hother => le_of_eq ?_⟩
    have hc : (univ.filter fun l => o l = some (Sum.inl x)).card = 1 := hx
    obtain ⟨z, hz⟩ := card_eq_one.1 hc
    have h1 : label ∈ univ.filter fun l => o l = some (Sum.inl x) := by simp [ho]
    have h2 : other ∈ univ.filter fun l => o l = some (Sum.inl x) := by simp [hother]
    rw [hz, mem_singleton] at h1 h2
    rw [h1, h2]

theorem sOwn_eq_zero (v : Finset (Fin n) → ℕ) {o : Own n} {x : Fin n} (hx : pSize o x = 1) :
    sOwn v o = 0 := by
  unfold sOwn
  exact sum_eq_zero fun d _ => sum_eq_zero fun π _ =>
    iteNeg (fun h => distOK_false hx d h.1) _ _

open Classical in
theorem owners_poly (τ : Fin n → Fin n → Prop) (v : Finset (Fin n) → ℕ) :
    (∑ o : Own n, if OwnerOK τ o then (X : ℚ[X]) ^ (hOf o).card * sOwn v o else 0) =
      decorationSum (filterRows τ) (fun F : SourceFilter τ => v F.val) := by
  let G : Own n → ℚ[X] := fun o => (X : ℚ[X]) ^ (hOf o).card * sOwn v o
  have step1 : (∑ o : Own n, if OwnerOK τ o then G o else 0) =
      ∑ o : Own n, ∑ H : Finset (Fin n), ∑ k : Grid (Inside H ⊕ SourceFilter τ) (Bnd H),
        if Cond τ H k o then G o else 0 := by
    refine sum_congr rfl fun o _ => ?_
    by_cases ho : OwnerOK τ o ∧ ∀ x, pSize o x ≠ 1
    · rw [itePos ho.1, sum_eq_single (hOf o), sum_eq_single (kOf (hOf o) o)]
      · rw [itePos ⟨ho.1, ho.2, rfl, rfl⟩]
      · intro k _ hk
        exact iteNeg (fun h => hk h.2.2.2.symm) _ _
      · intro h
        exact absurd (mem_univ _) h
      · intro H _ hH
        exact sum_eq_zero fun k _ => iteNeg (fun h => hH h.2.2.1.symm) _ _
      · intro h
        exact absurd (mem_univ _) h
    · have hz : (if OwnerOK τ o then G o else 0) = 0 := by
        by_cases h1 : OwnerOK τ o
        · rw [itePos h1]
          push Not at ho
          obtain ⟨x, hx⟩ := ho h1
          simp only [G, sOwn_eq_zero v hx, mul_zero]
        · exact iteNeg h1 _ _
      rw [hz]
      exact (sum_eq_zero fun H _ => sum_eq_zero fun k _ =>
        iteNeg (fun h => ho ⟨h.1, h.2.1⟩) _ _).symm
  rw [step1, sum_comm]
  unfold decorationSum
  refine sum_congr rfl fun H _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [fiber_sum H k G]
  simp only [Fintype.card_fin]
  by_cases hf : DemandHall (residual (filterRows τ) H) (values k) ∧ Positive (values k)
  · rw [itePos hf, itePos hf]
    unfold assembledSum
    refine sum_congr rfl fun a _ => ?_
    have hH : hOf (ownerOf a) = H := (cond_ownerOf hf a).2.2.1
    show (X : ℚ[X]) ^ (hOf (ownerOf a)).card * sOwn v (ownerOf a) = _
    rw [hH, sOwn_ownerOf v a, Fintype.prod_sum]
  · rw [iteNeg hf, iteNeg hf]

open Classical in
theorem objects_poly (τ : Fin n → Fin n → Prop) (v : Finset (Fin n) → ℕ) :
    (∑ obj : Obj n (univ.sum v), if Valid τ v obj then
      (X : ℚ[X]) ^ (stat obj.1 obj.2.2.2.1) else 0) =
      ∑ o : Own n, if OwnerOK τ o then (X : ℚ[X]) ^ (hOf o).card * sOwn v o else 0 := by
  have hT : ∀ J, v J ≤ univ.sum v := fun J => single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ J)
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun o _ => ?_
  by_cases ho : OwnerOK τ o
  · rw [itePos ho, sOwn, mul_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun π _ => ?_
    by_cases hdp : DistOK o d ∧ PermOK o d π
    · rw [itePos hdp, ← marks_sum v hT o d π, mul_sum]
      refine sum_congr rfl fun m _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun c _ => ?_
      by_cases hm : MarkOK v o d π m c
      · rw [itePos (show Valid τ v (o, d, π, m, c) from ⟨ho.1, ho.2, hdp.1, hdp.2, hm⟩),
          itePos hm, ← pow_add]
        rfl
      · rw [iteNeg (show ¬ Valid τ v (o, d, π, m, c) from fun h => hm h.2.2.2.2), iteNeg hm,
          mul_zero]
    · rw [iteNeg hdp, mul_zero]
      exact sum_eq_zero fun m _ => sum_eq_zero fun c _ =>
        iteNeg (show ¬ Valid τ v (o, d, π, m, c) from fun h => hdp ⟨h.2.2.1, h.2.2.2.1⟩) _ _
  · rw [iteNeg ho]
    exact sum_eq_zero fun d _ => sum_eq_zero fun π _ => sum_eq_zero fun m _ =>
      sum_eq_zero fun c _ =>
        iteNeg (show ¬ Valid τ v (o, d, π, m, c) from fun h => ho ⟨h.1, h.2.1⟩) _ _

open Classical in
theorem coeff_objects (τ : Fin n → Fin n → Prop) (v : Finset (Fin n) → ℕ) (i : ℕ) :
    (∑ obj : Obj n (univ.sum v), if Valid τ v obj then
      (X : ℚ[X]) ^ (stat obj.1 obj.2.2.2.1) else 0).coeff i =
      ((univ.filter fun obj : Obj n (univ.sum v) =>
        Valid τ v obj ∧ stat obj.1 obj.2.2.2.1 = i).card : ℚ) := by
  rw [finsetSum_coeff]
  rw [show (∑ obj : Obj n (univ.sum v), (if Valid τ v obj then
      (X : ℚ[X]) ^ (stat obj.1 obj.2.2.2.1) else 0).coeff i) =
      ∑ obj : Obj n (univ.sum v),
        if (Valid τ v obj ∧ stat obj.1 obj.2.2.2.1 = i) then (1 : ℚ) else 0 from
    sum_congr rfl fun obj _ => ?_]
  · rw [sum_boole]
  · by_cases hv : Valid τ v obj
    · rw [itePos hv, coeff_X_pow]
      by_cases hs : stat obj.1 obj.2.2.2.1 = i
      · rw [itePos hs.symm, itePos ⟨hv, hs⟩]
      · rw [iteNeg (fun h => hs h.symm), iteNeg (fun h => hs h.2)]
    · rw [iteNeg hv, coeff_zero, iteNeg (fun h => hv h.1)]

open Classical in
theorem main_count (n : ℕ) (τ : Fin n → Fin n → Prop) (hr : ∀ x, τ x x)
    (ht : ∀ x y z, τ x y → τ y z → τ x z) (v : Finset (Fin n) → ℕ)
    (hv : ∀ J, ¬ IsFilterT τ J → v J = 0) (t : ℕ) :
    n.factorial * ehrCount τ v t =
      (Finset.range (n + 1)).sum fun i =>
        (Finset.univ.filter fun object : Obj n (Finset.univ.sum v) =>
          Valid τ v object ∧ stat object.1 object.2.2.2.1 = i).card * t ^ i * (1 + t) ^ (n - i) := by
  classical
  have hN : Diagonal (filterRows τ) := filter_diagonal τ hr (fun h1 h2 => ht _ _ _ h1 h2)
  obtain ⟨hcount, hexp, _, _⟩ :=
    problem64 (filterRows τ) hN (fun F : SourceFilter τ => v F.val) postnikov14
  have hL : ehrCount τ v t = Nat.card {x : Fin n → ℕ //
      Capacity (filterRows τ) (dilatedWeights (fun F : SourceFilter τ => v F.val) t) x} := by
    unfold ehrCount
    exact lattice_count τ v hv (adjB τ) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (wtB v)
      (fun _ => rfl) (fun _ => rfl) t
  have hE : (ehrCount τ v t : ℚ) =
      (ehrhartPolynomial (filterRows τ) (fun F : SourceFilter τ => v F.val)).eval (t : ℚ) := by
    rw [hcount t, actual_ehrhart, hL]
  apply Nat.cast_injective (R := ℚ)
  push_cast
  rw [hE, hexp, magicExpansion, eval_finsetSum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [eval_mul, eval_C, eval_pow, eval_X, eval_add, eval_one]
  have hc : (n.factorial : ℚ) *
      (finalMagic (filterRows τ) (fun F : SourceFilter τ => v F.val)).coeff i =
      ((univ.filter fun obj : Obj n (univ.sum v) =>
        Valid τ v obj ∧ stat obj.1 obj.2.2.2.1 = i).card : ℚ) := by
    rw [← coeff_objects τ v i, objects_poly, owners_poly, decorationSum_eq_final, coeff_C_mul,
      Fintype.card_fin]
  rw [← hc]
  ring

theorem targetCopy : TargetCopy := targetCopy_of main_count

end Assembly

end L4HBridge
