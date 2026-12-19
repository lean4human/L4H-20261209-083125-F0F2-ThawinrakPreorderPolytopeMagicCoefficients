import Thawinrak.Zero.Lists

/-
Bridge for the Lean4Human preorder-polytope target of Thawinrak Problem 6.4, written for this
submission. The cycle starts and cycle lengths of the target are the record minima of the tails
and the lengths of their runs, so the target's mark conditions match the frozen mark conditions.
-/

namespace L4HZero

open Finset Equiv Equiv.Perm L4HBridge

variable {n : ℕ}

theorem cycleStart_iff (s : Fin n → Fin (n + 1)) (w : Perm (Fin n)) (x j : Fin n) :
    thawinrakCycleStart s w x j ↔
      (InBlk (fun y => (s y).val) x j ∧ bst (fun y => (s y).val) x + 2 ≤ j) ∧
        Rec (loR (fun y => (s y).val)) w j := by
  unfold thawinrakCycleStart
  rw [inTail_iff]
  apply and_congr_right
  rintro ⟨hb, h2⟩
  unfold Rec
  rw [loR_some hb, if_neg (by omega)]
  constructor
  · intro h q hq1 hq2
    refine h q ((inTail_iff s x q).2 ⟨⟨by omega, ?_⟩, hq1⟩) (Fin.lt_iff_val_lt_val.2 hq2)
    unfold InBlk at hb
    omega
  · intro h k hk hkj
    rw [inTail_iff] at hk
    exact h k hk.2 (Fin.lt_iff_val_lt_val.1 hkj)

theorem cycleLength_eq (s : Fin n → Fin (n + 1)) (hS : SzOK (fun y => (s y).val))
    (w : Perm (Fin n)) {x j : Fin n} (hc : thawinrakCycleStart s w x j) :
    thawinrakCycleLength s w x j =
      (univ.filter fun q : Fin n => loR (fun y => (s y).val) q = loR (fun y => (s y).val) j ∧
        rs (loR (fun y => (s y).val)) w q = rs (loR (fun y => (s y).val)) w j).card := by
  classical
  have hR := regOK hS.le
  obtain ⟨⟨hb, h2⟩, hrec⟩ := (cycleStart_iff s w x j).1 hc
  have hloj : loR (fun y => (s y).val) j = bst (fun y => (s y).val) x + 2 := by
    rw [loR_some hb, if_neg (by omega)]
  have hrsj := rs_self hR hrec
  unfold thawinrakCycleLength
  rw [length_finRange_filter]
  congr 1
  apply filter_congr
  intro k _
  rw [decide_eq_true_iff, hrsj]
  constructor
  · rintro ⟨hk, hjk, hno⟩
    obtain ⟨hbk, h2k⟩ := (inTail_iff s x k).1 hk
    have hlok : loR (fun y => (s y).val) k = bst (fun y => (s y).val) x + 2 := by
      rw [loR_some hbk, if_neg (by omega)]
    refine ⟨hlok.trans hloj.symm, rs_eq hR (by rw [hlok]; omega) hjk hrec ?_⟩
    intro l hl1 hl2 hl3
    apply hno l (Fin.lt_iff_val_lt_val.2 hl1) (Fin.le_iff_val_le_val.2 hl2)
    refine (cycleStart_iff s w x l).2 ⟨⟨?_, by omega⟩, hl3⟩
    unfold InBlk at hbk ⊢
    omega
  · rintro ⟨hlo, hrs⟩
    have hpb := pblk_of_loR hlo
    rw [pblk_eq_some hb, pblk_some_iff] at hpb
    have h2k : bst (fun y => (s y).val) x + 2 ≤ k := by
      have := hlo
      rw [hloj, loR_some hpb] at this
      split_ifs at this <;> omega
    have hjk : (j : ℕ) ≤ k := by
      have := (rs_spec (w := w) hR k).2.1
      rw [hrs] at this
      exact this
    refine ⟨(inTail_iff s x k).2 ⟨hpb, h2k⟩, Fin.le_iff_val_le_val.2 hjk, fun l hl1 hl2 hl3 => ?_⟩
    obtain ⟨⟨_, h2l⟩, hrl⟩ := (cycleStart_iff s w x l).1 hl3
    have := le_rs (w := w) hR (p := k) (q := l) (by rw [hlo, hloj]; exact h2l)
      (Fin.le_iff_val_le_val.1 hl2) hrl
    rw [hrs] at this
    exact absurd (Fin.lt_iff_val_lt_val.1 hl1) (by omega)

theorem active_iff (s : Fin n → Fin (n + 1)) (hS : SzOK (fun y => (s y).val)) {w : Perm (Fin n)}
    (hF : FirstOK (fun y => (s y).val) w) (p : Fin n) :
    (IsCycMin (foata (loR (fun y => (s y).val)) (hiR (fun y => (s y).val)) w) (w p) ∧
        ¬ Reserved (ownW (fun y => (s y).val) w) (distW (fun y => (s y).val) w) (w p)) ↔
      (∃ x, thawinrakCycleStart s w x p) ∨
        (tot (fun y => (s y).val) ≤ p ∧ Rec (loR (fun y => (s y).val)) w p) := by
  have hR := regOK hS.le
  rw [isCycMin_foata hR, reserved_iff hS hF, pinv_app]
  constructor
  · rintro ⟨hrec, hres⟩
    rcases inBlk_or_tot (sz := fun y => (s y).val) p with ⟨x, hx⟩ | hp
    · left
      refine ⟨x, (cycleStart_iff s w x p).2 ⟨⟨hx, ?_⟩, hrec⟩⟩
      by_contra hc
      exact hres ⟨x, hx, by omega⟩
    · exact Or.inr ⟨hp, hrec⟩
  · rintro (⟨x, hc⟩ | ⟨hp, hrec⟩)
    · obtain ⟨⟨hx, h2⟩, hrec⟩ := (cycleStart_iff s w x p).1 hc
      refine ⟨hrec, fun ⟨y, hy, hlt⟩ => ?_⟩
      rw [inBlk_unique hy hx] at hlt
      omega
    · exact ⟨hrec, fun ⟨y, hy, _⟩ => not_inBlk_of_tot hp hy⟩

theorem markCase_inl (s : Fin n → Fin (n + 1)) {w : Perm (Fin n)} {T : ℕ}
    (m : Fin n → Fin (n + 1)) (π : Perm (Fin n)) {x p : Fin n}
    (hx : InBlk (fun y => (s y).val) x p) :
    MarkCase (fun _ => 0) (ownW (fun y => (s y).val) w) π (fun l => m (w⁻¹ l))
        (fun _ => (0 : Fin (T + 1))) (w p) ↔ (m p).val ≤ (cyc π (w p)).card := by
  have ho : ownW (fun y => (s y).val) w (w p) = some (Sum.inl x) := by
    rw [ownW_eq_inl, pinv_app]
    exact hx
  unfold MarkCase
  rw [ho]
  simp [pinv_app]

theorem markCase_none (s : Fin n → Fin (n + 1)) {w : Perm (Fin n)} {T : ℕ}
    (m : Fin n → Fin (n + 1)) (π : Perm (Fin n)) {p : Fin n}
    (hp : tot (fun y => (s y).val) ≤ p) :
    MarkCase (fun _ => 0) (ownW (fun y => (s y).val) w) π (fun l => m (w⁻¹ l))
        (fun _ => (0 : Fin (T + 1))) (w p) ↔ m p = 0 := by
  have ho : ownW (fun y => (s y).val) w (w p) = none := by
    rw [ownW_eq_none, pinv_app]
    exact pblk_eq_none hp
  unfold MarkCase
  rw [ho]
  simp [pinv_app]

theorem markOK_iff (s : Fin n → Fin (n + 1)) (hS : SzOK (fun y => (s y).val))
    {w : Perm (Fin n)} (hF : FirstOK (fun y => (s y).val) w) {T : ℕ} (m : Fin n → Fin (n + 1)) :
    MarkOK (fun _ => 0) (ownW (fun y => (s y).val) w) (distW (fun y => (s y).val) w)
        (foata (loR (fun y => (s y).val)) (hiR (fun y => (s y).val)) w) (fun l => m (w⁻¹ l))
        (fun _ => (0 : Fin (T + 1))) ↔
      ((∀ j, (∀ x, ¬ thawinrakCycleStart s w x j) → m j = 0) ∧
        ∀ x j, thawinrakCycleStart s w x j → (m j).val ≤ thawinrakCycleLength s w x j) := by
  have hR := regOK hS.le
  have hcard : ∀ x j, thawinrakCycleStart s w x j →
      (cyc (foata (loR (fun y => (s y).val)) (hiR (fun y => (s y).val)) w) (w j)).card =
        thawinrakCycleLength s w x j := fun x j hc => by
    rw [card_cyc_foata hR, cycleLength_eq s hS w hc]
  constructor
  · intro h
    constructor
    · intro j hj
      have hw := h (w j)
      by_cases hA : (∃ x, thawinrakCycleStart s w x j) ∨
          (tot (fun y => (s y).val) ≤ j ∧ Rec (loR (fun y => (s y).val)) w j)
      · rcases hA with ⟨x, hx⟩ | ⟨hp, hrec⟩
        · exact absurd hx (hj x)
        · exact (markCase_none s m _ hp).1 (hw.1 ((active_iff s hS hF j).2 (Or.inr ⟨hp, hrec⟩)))
      · have := (hw.2 (fun h' => hA ((active_iff s hS hF j).1 h'))).1
        simpa [pinv_app] using this
    · intro x j hc
      have hx := ((cycleStart_iff s w x j).1 hc).1.1
      have := (markCase_inl s m _ hx).1 ((h (w j)).1 ((active_iff s hS hF j).2 (Or.inl ⟨x, hc⟩)))
      rwa [hcard x j hc] at this
  · rintro ⟨h1, h2⟩ l
    rw [← papp_inv w l]
    set p := w⁻¹ l
    constructor
    · intro hA
      rcases (active_iff s hS hF p).1 hA with ⟨x, hc⟩ | ⟨hp, _⟩
      · have hx := ((cycleStart_iff s w x p).1 hc).1.1
        rw [markCase_inl s m _ hx, hcard x p hc]
        exact h2 x p hc
      · rw [markCase_none s m _ hp]
        exact h1 p fun x hc => not_inBlk_of_tot hp ((cycleStart_iff s w x p).1 hc).1.1
    · intro hA
      refine ⟨?_, rfl⟩
      simp only [pinv_app]
      exact h1 p fun x hc => hA ((active_iff s hS hF p).2 (Or.inl ⟨x, hc⟩))

end L4HZero
