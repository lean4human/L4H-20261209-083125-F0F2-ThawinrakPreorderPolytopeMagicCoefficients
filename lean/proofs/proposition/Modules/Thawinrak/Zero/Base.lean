import Thawinrak.Zero.Fiber

/-
Bridge for the Lean4Human preorder-polytope target of Thawinrak Problem 6.4, written for this
submission. For an owner with distinguished labels as in the frozen objects, the classes of labels
have the sizes of the classes of positions, so some word realizes the owner and the distinguished
labels with the least label of each block first.
-/

namespace L4HZero

open Finset Equiv Equiv.Perm L4HBridge

variable {n : ℕ} {o : Own n} {d : Fin n → Option (Fin n)}

theorem sum_pSize (hno : ∀ l J, o l ≠ some (Sum.inr J)) :
    ∑ x, pSize o x + (univ.filter fun l => o l = none).card = n := by
  classical
  have h := card_eq_sum_card_fiberwise (f := o) (s := (univ : Finset (Fin n))) (t := univ)
    (fun _ _ => mem_univ _)
  rw [card_univ, Fintype.card_fin, Fintype.sum_option, Fintype.sum_sum_type] at h
  have h0 : ∀ J : Finset (Fin n), (univ.filter fun l => o l = some (Sum.inr J)).card = 0 :=
    fun J => by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro l _
      exact hno l J
  simp only [h0, sum_const_zero, add_zero] at h
  have e : ∑ x, pSize o x = ∑ x, (univ.filter fun l => o l = some (Sum.inl x)).card := rfl
  omega

theorem szOK_of (hno : ∀ l J, o l ≠ some (Sum.inr J)) (hd : DistOK o d) :
    SzOK (fun x => pSize o x) where
  two x := by
    by_cases h1 : pSize o x = 1
    · exact absurd hd (distOK_false h1 d)
    · omega
  le := by
    have := sum_pSize hno
    show ∑ y, pSize o y ≤ n
    omega

theorem card_lab0 (x : Fin n) :
    (univ.filter fun l => o l = some (Sum.inl x) ∧ lidx o d x l = 0).card =
      if 0 < pSize o x then 1 else 0 := by
  by_cases hx : 0 < pSize o x
  · obtain ⟨a, ha⟩ := exists_least hx
    rw [if_pos hx, card_eq_one]
    refine ⟨a, ?_⟩
    ext l
    simp only [mem_filter, mem_univ, true_and, mem_singleton, lidx_zero]
    constructor
    · rintro ⟨_, hl⟩
      exact least_unique hl ha
    · rintro rfl
      exact ⟨ha.1, ha⟩
  · rw [if_neg hx, card_eq_zero, filter_eq_empty_iff]
    rintro l _ ⟨h, _⟩
    exact hx (pos_of_owner h)

theorem card_lab1 (hd : DistOK o d) (x : Fin n) :
    (univ.filter fun l => o l = some (Sum.inl x) ∧ lidx o d x l = 1).card =
      if 0 < pSize o x then 1 else 0 := by
  have hx := (distOK_iff o d).1 hd x
  rcases hdx : d x with _ | l1
  · rw [hdx] at hx
    have h0 : pSize o x = 0 := hx
    rw [h0, if_neg (lt_irrefl 0), card_eq_zero, filter_eq_empty_iff]
    rintro l _ ⟨_, hl⟩
    rw [lidx_one, hdx] at hl
    exact absurd hl.2 (by simp)
  · rw [hdx] at hx
    obtain ⟨ho, hnl⟩ : o l1 = some (Sum.inl x) ∧ ¬ IsLeastL o x l1 := hx
    rw [if_pos (pos_of_owner ho), card_eq_one]
    refine ⟨l1, ?_⟩
    ext l
    simp only [mem_filter, mem_univ, true_and, mem_singleton, lidx_one, hdx, Option.some.injEq]
    constructor
    · rintro ⟨_, _, rfl⟩
      rfl
    · rintro rfl
      exact ⟨ho, hnl, rfl⟩

theorem card_lab2 (hd : DistOK o d) (x : Fin n) :
    (univ.filter fun l => o l = some (Sum.inl x) ∧ lidx o d x l = 2).card = pSize o x - 2 := by
  by_cases hx : 0 < pSize o x
  · obtain ⟨a, ha⟩ := exists_least hx
    have hdx0 := (distOK_iff o d).1 hd x
    rcases hdx : d x with _ | l1
    · rw [hdx] at hdx0
      have h0 : pSize o x = 0 := hdx0
      omega
    · rw [hdx] at hdx0
      obtain ⟨ho, hnl⟩ : o l1 = some (Sum.inl x) ∧ ¬ IsLeastL o x l1 := hdx0
      have hne : l1 ≠ a := fun h => hnl (h ▸ ha)
      have e : (univ.filter fun l => o l = some (Sum.inl x) ∧ lidx o d x l = 2) =
          ((univ.filter fun l => o l = some (Sum.inl x)).erase a).erase l1 := by
        ext l
        simp only [mem_filter, mem_univ, true_and, mem_erase, lidx_two, hdx, ne_eq,
          Option.some.injEq]
        constructor
        · rintro ⟨hol, hl1, hl2⟩
          refine ⟨fun h => hl2 h.symm, fun h => hl1 (h ▸ ha), hol⟩
        · rintro ⟨hl1, hl2, hol⟩
          exact ⟨hol, fun h => hl2 (least_unique h ha), fun h => hl1 h.symm⟩
      rw [e, card_erase_of_mem, card_erase_of_mem (fiber_mem ha.1), ← pSize_eq_card]
      · omega
      · exact mem_erase.2 ⟨hne, fiber_mem ho⟩
  · have h0 : pSize o x = 0 := by omega
    rw [h0, card_eq_zero, filter_eq_empty_iff]
    rintro l _ ⟨h, _⟩
    exact hx (pos_of_owner h)

theorem card_lab_some (hno : ∀ l J, o l ≠ some (Sum.inr J)) (hd : DistOK o d) (x : Fin n)
    (k : Fin 3) :
    (univ.filter fun l => labCls o d l = some (x, k)).card =
      if k = 2 then pSize o x - 2 else if 0 < pSize o x then 1 else 0 := by
  rw [filter_congr (fun l _ => labCls_some hno)]
  have key : ∀ k : Fin 3, k ≠ 2 → k ≠ 1 → k = 0 := by decide
  by_cases hk2 : k = 2
  · subst hk2
    rw [card_lab2 hd, if_pos rfl]
  · by_cases hk1 : k = 1
    · subst hk1
      rw [card_lab1 hd, if_neg (show ¬ ((1 : Fin 3) = 2) by decide)]
    · rw [key k hk2 hk1, card_lab0, if_neg (show ¬ ((0 : Fin 3) = 2) by decide)]

theorem card_lab_none (hno : ∀ l J, o l ≠ some (Sum.inr J)) :
    (univ.filter fun l => labCls o d l = none).card = n - tot (fun x => pSize o x) := by
  rw [filter_congr (fun l _ => labCls_none hno)]
  have := sum_pSize hno
  show _ = n - ∑ y, pSize o y
  omega

theorem fiber_card_eq (hno : ∀ l J, o l ≠ some (Sum.inr J)) (hd : DistOK o d)
    (c : Option (Fin n × Fin 3)) :
    (univ.filter fun p : Fin n => posCls (fun x => pSize o x) p = c).card =
      (univ.filter fun l : Fin n => labCls o d l = c).card := by
  have hS := szOK_of hno hd
  rcases c with _ | ⟨x, k⟩
  · rw [card_pos_none hS.le, card_lab_none hno]
  · rw [card_pos_some hS, card_lab_some hno hd]

theorem exists_base (hno : ∀ l J, o l ≠ some (Sum.inr J)) (hd : DistOK o d) :
    ∃ w0 : Perm (Fin n), ∀ p, labCls o d (w0 p) = posCls (fun x => pSize o x) p := by
  classical
  have e : ∀ c, {p // posCls (fun x => pSize o x) p = c} ≃ {l // labCls o d l = c} := fun c =>
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact fiber_card_eq hno hd c)
  exact ⟨Equiv.ofFiberEquiv e, fun p => Equiv.ofFiberEquiv_map e p⟩

theorem base_props (hno : ∀ l J, o l ≠ some (Sum.inr J)) (hd : DistOK o d) {w0 : Perm (Fin n)}
    (hw : ∀ p, labCls o d (w0 p) = posCls (fun x => pSize o x) p) :
    FirstOK (fun x => pSize o x) w0 ∧ ownW (fun x => pSize o x) w0 = o ∧
      distW (fun x => pSize o x) w0 = d := by
  have hS := szOK_of hno hd
  refine ⟨?_, ?_, ?_⟩
  · intro x j hj1 hj2
    have hjb : InBlk (fun x => pSize o x) x j := ⟨hj1, hj2⟩
    have hjn := j.isLt
    obtain ⟨first, hfirst⟩ : ∃ f : Fin n, (f : ℕ) = bst (fun x => pSize o x) x :=
      ⟨⟨bst (fun x => pSize o x) x, by omega⟩, rfl⟩
    refine ⟨first, hfirst, ?_⟩
    have hf : posCls (fun x => pSize o x) first = some (x, 0) :=
      posCls_some.2 ⟨by unfold InBlk at hjb ⊢; omega, by simp [kidx, hfirst]⟩
    rw [← hw, labCls_some hno, lidx_zero] at hf
    have hj : posCls (fun x => pSize o x) j = some (x, kidx (bst (fun x => pSize o x) x) j) :=
      posCls_some.2 ⟨hjb, rfl⟩
    rw [← hw, labCls_some hno] at hj
    exact hf.2.2 _ hj.1
  · funext l
    rw [← papp_inv w0 l]
    unfold ownW
    rw [pinv_app]
    have hl := hw (w0⁻¹ l)
    rw [papp_inv] at hl ⊢
    rcases hol : o l with _ | (x | J)
    · rw [(labCls_none hno).2 hol, eq_comm, posCls_none] at hl
      rw [pblk_eq_none hl]
      rfl
    · have h1 : labCls o d l = some (x, lidx o d x l) := (labCls_some hno).2 ⟨hol, rfl⟩
      rw [h1, eq_comm, posCls_some] at hl
      rw [pblk_eq_some hl.1]
      rfl
    · exact absurd hol (hno l J)
  · funext x
    rcases hS.two x with h0 | h2
    · rw [(distW_eq_none hS).2 h0]
      have hx := (distOK_iff o d).1 hd x
      rcases hdx : d x with _ | l
      · rfl
      · rw [hdx] at hx
        obtain ⟨ho, _⟩ : o l = some (Sum.inl x) ∧ ¬ IsLeastL o x l := hx
        exact absurd (pos_of_owner ho) (by omega)
    · have := bst_add_le_tot (sz := fun x => pSize o x) x
      have hle := hS.le
      set q : Fin n := ⟨bst (fun x => pSize o x) x + 1, by omega⟩ with hq
      have hf : posCls (fun x => pSize o x) q = some (x, 1) :=
        posCls_some.2 ⟨by simp only [InBlk, hq] at h2 ⊢; omega, by simp [kidx, hq]⟩
      rw [← hw, labCls_some hno, lidx_one] at hf
      rw [hf.2.2]
      exact (distW_eq_some hS).2 ⟨h2, by rw [pinv_app, hq]⟩

end L4HZero
