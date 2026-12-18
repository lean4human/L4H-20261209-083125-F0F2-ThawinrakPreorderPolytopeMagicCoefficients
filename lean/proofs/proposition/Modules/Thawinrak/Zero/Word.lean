import Thawinrak.Zero.Layout

/-
Bridge for the Lean4Human preorder-polytope target of Thawinrak Problem 6.4, written for this
submission. A word places labels at positions. It gives each label the block of its position,
distinguishes the label at the second position of each block and reads off the Foata-type
permutation. These satisfy the owner, distinguished-label and permutation conditions.
-/

namespace L4HZero

open Finset Equiv Equiv.Perm L4HBridge

variable {n : ℕ}

section Defs
variable (sz : Fin n → ℕ) (w : Perm (Fin n))

noncomputable def ownW : Own n := fun l => (pblk sz (w⁻¹ l)).map Sum.inl

noncomputable def distW (x : Fin n) : Option (Fin n) :=
  if h : 2 ≤ sz x ∧ bst sz x + 1 < n then some (w ⟨bst sz x + 1, h.2⟩) else none

/-- The first position of each block carries its least label. -/
def FirstOK : Prop :=
  ∀ x j : Fin n, bst sz x ≤ j.val → j.val < bst sz x + sz x →
    ∃ first : Fin n, first.val = bst sz x ∧ w first ≤ w j

end Defs

variable {sz : Fin n → ℕ} {w : Perm (Fin n)}

theorem ownW_eq_inl {l x : Fin n} : ownW sz w l = some (Sum.inl x) ↔ InBlk sz x (w⁻¹ l) := by
  unfold ownW
  rw [← pblk_some_iff]
  constructor
  · intro h
    rcases hp : pblk sz (w⁻¹ l) with _ | y
    · rw [hp] at h
      exact absurd h (by simp)
    · rw [hp] at h
      simp only [Option.map_some, Option.some.injEq, Sum.inl.injEq] at h
      rw [h]
  · intro h
    rw [h]
    rfl

theorem ownW_eq_none {l : Fin n} : ownW sz w l = none ↔ pblk sz (w⁻¹ l) = none := by
  unfold ownW
  exact Option.map_eq_none_iff

theorem ownW_ne_inr {l : Fin n} {J : Finset (Fin n)} : ownW sz w l ≠ some (Sum.inr J) := by
  unfold ownW
  rcases pblk sz (w⁻¹ l) with _ | y <;> simp

theorem card_filter_perm (w : Perm (Fin n)) (P : Fin n → Prop) [DecidablePred P] :
    (univ.filter fun l => P (w⁻¹ l)).card = (univ.filter P).card := by
  symm
  rw [← card_map w.toEmbedding]
  congr 1
  ext l
  simp only [mem_filter, mem_univ, true_and, mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rwa [pinv_app]
  · intro h
    exact ⟨w⁻¹ l, h, papp_inv w l⟩

theorem pSize_ownW (hle : tot sz ≤ n) (x : Fin n) : pSize (ownW sz w) x = sz x := by
  classical
  unfold pSize bSize
  have hc := card_filter_perm w (fun p : Fin n => InBlk sz x p)
  rw [← card_inBlk hle x, ← hc]
  congr 1
  apply filter_congr
  intro l _
  exact ownW_eq_inl

theorem bst_lt (hle : tot sz ≤ n) {x : Fin n} (h : 0 < sz x) : bst sz x < n := by
  have := bst_add_le_tot (sz := sz) x
  omega

theorem isLeastL_ownW (hF : FirstOK sz w) {x l : Fin n} :
    IsLeastL (ownW sz w) x l ↔ InBlk sz x (w⁻¹ l) ∧ ((w⁻¹ l : Fin n) : ℕ) = bst sz x := by
  constructor
  · rintro ⟨ho, hmin⟩
    have hb := ownW_eq_inl.1 ho
    refine ⟨hb, ?_⟩
    obtain ⟨first, hf1, hf2⟩ := hF x (w⁻¹ l) hb.1 hb.2
    rw [papp_inv] at hf2
    have hfb : InBlk sz x first := by
      unfold InBlk at hb ⊢
      omega
    have hown : ownW sz w (w first) = some (Sum.inl x) := by
      rw [ownW_eq_inl, pinv_app]
      exact hfb
    have := le_antisymm hf2 (hmin _ hown)
    rw [← this, pinv_app]
    exact hf1
  · rintro ⟨hb, he⟩
    refine ⟨ownW_eq_inl.2 hb, fun other ho => ?_⟩
    have hb' := ownW_eq_inl.1 ho
    obtain ⟨first, hf1, hf2⟩ := hF x (w⁻¹ other) hb'.1 hb'.2
    rw [papp_inv] at hf2
    have : first = w⁻¹ l := Fin.ext (by rw [hf1, he])
    rw [this, papp_inv] at hf2
    exact hf2

theorem distW_eq_some (hS : SzOK sz) {x l : Fin n} :
    distW sz w x = some l ↔ 2 ≤ sz x ∧ ((w⁻¹ l : Fin n) : ℕ) = bst sz x + 1 := by
  unfold distW
  by_cases h : 2 ≤ sz x ∧ bst sz x + 1 < n
  · rw [dif_pos h]
    simp only [Option.some.injEq]
    constructor
    · intro he
      rw [← he, pinv_app]
      exact ⟨h.1, rfl⟩
    · rintro ⟨_, he⟩
      have : (⟨bst sz x + 1, h.2⟩ : Fin n) = w⁻¹ l := Fin.ext he.symm
      rw [this, papp_inv]
  · rw [dif_neg h]
    simp only [reduceCtorEq, false_iff, not_and]
    intro h2 _
    have := bst_add_le_tot (sz := sz) x
    exact h ⟨h2, by have := hS.le; omega⟩

theorem distW_eq_none (hS : SzOK sz) {x : Fin n} : distW sz w x = none ↔ sz x = 0 := by
  unfold distW
  by_cases h : 2 ≤ sz x ∧ bst sz x + 1 < n
  · rw [dif_pos h]
    simp only [reduceCtorEq, false_iff]
    omega
  · rw [dif_neg h]
    simp only [true_iff]
    have := bst_add_le_tot (sz := sz) x
    have := hS.le
    rcases hS.two x with h0 | h2
    · exact h0
    · exact absurd ⟨h2, by omega⟩ h

theorem reserved_iff (hS : SzOK sz) (hF : FirstOK sz w) {l : Fin n} :
    Reserved (ownW sz w) (distW sz w) l ↔
      ∃ x, InBlk sz x (w⁻¹ l) ∧ ((w⁻¹ l : Fin n) : ℕ) < bst sz x + 2 := by
  constructor
  · rintro ⟨x, hx | hx⟩
    · obtain ⟨hb, he⟩ := (isLeastL_ownW hF).1 hx
      exact ⟨x, hb, by omega⟩
    · obtain ⟨h2, he⟩ := (distW_eq_some hS).1 hx
      exact ⟨x, by unfold InBlk; omega, by omega⟩
  · rintro ⟨x, hb, hlt⟩
    refine ⟨x, ?_⟩
    by_cases he : ((w⁻¹ l : Fin n) : ℕ) = bst sz x
    · exact Or.inl ((isLeastL_ownW hF).2 ⟨hb, he⟩)
    · right
      unfold InBlk at hb
      exact (distW_eq_some hS).2 ⟨by omega, by omega⟩

theorem distOK_word (hS : SzOK sz) (hF : FirstOK sz w) : DistOK (ownW sz w) (distW sz w) := by
  rw [distOK_iff]
  intro x
  rcases hd : distW sz w x with _ | l
  · show pSize (ownW sz w) x = 0
    rw [pSize_ownW hS.le]
    exact (distW_eq_none hS).1 hd
  · show ownW sz w l = some (Sum.inl x) ∧ ¬ IsLeastL (ownW sz w) x l
    obtain ⟨h2, he⟩ := (distW_eq_some hS).1 hd
    refine ⟨ownW_eq_inl.2 (by unfold InBlk; omega), fun hl => ?_⟩
    have := ((isLeastL_ownW hF).1 hl).2
    omega

theorem nu_single {lo hi : Fin n → ℕ} (hR : RegOK lo hi) {p : Fin n} (hlo : lo p = p)
    (hhi : hi p = p + 1) : nu lo hi w p = p := by
  have hrec : Rec lo w p := rec_of_lo hR hlo.symm
  rw [nu_wrap hR (fun q hq hqh => by omega), rs_self hR hrec]

theorem foata_reserved (hS : SzOK sz) (hF : FirstOK sz w) {l : Fin n}
    (h : Reserved (ownW sz w) (distW sz w) l) : foata (loR sz) (hiR sz) w l = l := by
  obtain ⟨x, hb, hlt⟩ := (reserved_iff hS hF).1 h
  have hR := regOK hS.le
  have e1 : loR sz (w⁻¹ l) = w⁻¹ l := by rw [loR_some hb, if_pos hlt]
  have e2 : hiR sz (w⁻¹ l) = (w⁻¹ l : Fin n) + 1 := by rw [hiR_some hb, if_pos hlt]
  conv_lhs => rw [← papp_inv w l]
  rw [foata_apply, nu_single hR e1 e2, papp_inv]

theorem permOK_word (hS : SzOK sz) (hF : FirstOK sz w) :
    PermOK (ownW sz w) (distW sz w) (foata (loR sz) (hiR sz) w) := by
  intro l
  refine ⟨?_, foata_reserved hS hF⟩
  have hR := regOK hS.le
  conv_lhs => rw [← papp_inv w l]
  rw [foata_apply]
  unfold ownW
  rw [pinv_app, pblk_of_loR (nu_seg (w := w) hR (w⁻¹ l)).1]

theorem lo_det (hS : SzOK sz) {w1 w2 : Perm (Fin n)} (hF1 : FirstOK sz w1) (hF2 : FirstOK sz w2)
    (ho : ownW sz w1 = ownW sz w2) (hd : distW sz w1 = distW sz w2) (l : Fin n) :
    loR sz (w1⁻¹ l) = loR sz (w2⁻¹ l) := by
  rcases inBlk_or_tot (sz := sz) (w1⁻¹ l) with ⟨x, hx⟩ | hp
  · have hy : InBlk sz x (w2⁻¹ l) := by
      rw [← ownW_eq_inl, ← ho, ownW_eq_inl]
      exact hx
    have e0 : ((w1⁻¹ l : Fin n) : ℕ) = bst sz x ↔ ((w2⁻¹ l : Fin n) : ℕ) = bst sz x := by
      constructor
      · intro h
        have := (isLeastL_ownW hF1).2 ⟨hx, h⟩
        rw [ho] at this
        exact ((isLeastL_ownW hF2).1 this).2
      · intro h
        have := (isLeastL_ownW hF2).2 ⟨hy, h⟩
        rw [← ho] at this
        exact ((isLeastL_ownW hF1).1 this).2
    have e1 : ((w1⁻¹ l : Fin n) : ℕ) = bst sz x + 1 ↔ ((w2⁻¹ l : Fin n) : ℕ) = bst sz x + 1 := by
      constructor
      · intro h
        have h2 : 2 ≤ sz x := by unfold InBlk at hx; omega
        exact ((distW_eq_some hS).1 (hd ▸ (distW_eq_some hS).2 ⟨h2, h⟩)).2
      · intro h
        have h2 : 2 ≤ sz x := by unfold InBlk at hy; omega
        exact ((distW_eq_some hS).1 (hd.symm ▸ (distW_eq_some hS).2 ⟨h2, h⟩)).2
    rw [loR_some hx, loR_some hy]
    unfold InBlk at hx hy
    by_cases a0 : ((w1⁻¹ l : Fin n) : ℕ) = bst sz x
    · have b0 := e0.1 a0
      rw [if_pos (by omega), if_pos (by omega)]
      omega
    · have b0 : ¬ ((w2⁻¹ l : Fin n) : ℕ) = bst sz x := fun h => a0 (e0.2 h)
      by_cases a1 : ((w1⁻¹ l : Fin n) : ℕ) = bst sz x + 1
      · have b1 := e1.1 a1
        rw [if_pos (by omega), if_pos (by omega)]
        omega
      · have b1 : ¬ ((w2⁻¹ l : Fin n) : ℕ) = bst sz x + 1 := fun h => a1 (e1.2 h)
        rw [if_neg (by omega), if_neg (by omega)]
  · have hq : tot sz ≤ w2⁻¹ l := by
      by_contra hc
      obtain ⟨y, hy⟩ := exists_inBlk (sz := sz) (by omega : ((w2⁻¹ l : Fin n) : ℕ) < tot sz)
      have := ownW_eq_inl.2 hy
      rw [← ho, ownW_eq_inl] at this
      exact not_inBlk_of_tot hp this
    rw [loR_none hp, loR_none hq]

end L4HZero
