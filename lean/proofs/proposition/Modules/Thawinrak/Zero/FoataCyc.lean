import Thawinrak.Zero.Foata

/-
Bridge for the Lean4Human preorder-polytope target of Thawinrak Problem 6.4, written for this
submission. The cycles of the Foata-type permutation are the runs between records, their least
labels are the records, and the word is recovered from the permutation.
-/

namespace L4HZero

open Finset Equiv Equiv.Perm

variable {n : ℕ}

section Lemmas
variable {lo hi : Fin n → ℕ} {w : Perm (Fin n)}

theorem sameCycle_rs (hR : RegOK lo hi) (p : Fin n) : ∀ d : ℕ, ∀ q : Fin n,
    (q : ℕ) = rs lo w p + d → lo q = lo p → rs lo w q = rs lo w p →
      (nu lo hi w).SameCycle (rs lo w p) q := by
  obtain ⟨s1, s2, s3⟩ := rs_spec (w := w) hR p
  intro d
  induction d with
  | zero =>
    intro q hq _ _
    rw [Fin.ext (by omega : (q : ℕ) = rs lo w p)]
  | succ d ih =>
    intro q hq hlo hrs
    have hq' : (rs lo w p : ℕ) + d < n := lt_of_lt_of_le (by omega) (Nat.succ_le_of_lt q.isLt)
    let q' : Fin n := ⟨rs lo w p + d, hq'⟩
    have hnr : ¬ Rec lo w q := by
      intro h
      have := rs_self hR h
      rw [hrs] at this
      have := congrArg Fin.val this
      omega
    have hreg := hR.reg q q' (by simp only [q']; rw [hlo]; omega)
      (by simp only [q']; have := hR.lt_hi q; omega)
    have hlo' : lo q' = lo p := hreg.1.trans hlo
    have hrs' : rs lo w q' = rs lo w p := by
      refine rs_eq hR (by rw [hlo']; exact s1) (by simp [q']) s3 ?_
      intro l hl1 hl2 hl3
      have := le_rs hR (p := q) (q := l) (by rw [hlo]; omega) (by simp only [q'] at hl2; omega) hl3
      rw [hrs] at this
      omega
    have h1 := ih q' rfl hlo' hrs'
    have h2 : nu lo hi w q' = q :=
      nu_cont hR (by simp only [q']; omega) (by rw [hreg.2]; exact hR.lt_hi q) hnr
    rw [← h2]
    exact (sameCycle_apply_right).2 h1

theorem sameCycle_nu (hR : RegOK lo hi) (p q : Fin n) :
    (nu lo hi w).SameCycle p q ↔ lo q = lo p ∧ rs lo w q = rs lo w p := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    rw [← hk]
    exact nu_pow_seg hR p k
  · rintro ⟨h1, h2⟩
    obtain ⟨s1, s2, _⟩ := rs_spec (w := w) hR p
    obtain ⟨t1, t2, _⟩ := rs_spec (w := w) hR q
    have hp := sameCycle_rs (w := w) hR p ((p : ℕ) - rs lo w p) p (by omega) rfl rfl
    have hq := sameCycle_rs (w := w) hR p ((q : ℕ) - rs lo w p) q (by rw [← h2]; omega) h1 h2
    exact hp.symm.trans hq

theorem runmin (hR : RegOK lo hi) : ∀ m : ℕ, ∀ q : Fin n, (q : ℕ) = m →
    ∀ p' : Fin n, lo q ≤ p' → (p' : ℕ) ≤ q → w (rs lo w q) ≤ w p' := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro q hqm p' hp1 hp2
    by_cases hrec : Rec lo w q
    · rw [rs_self hR hrec]
      by_cases hpq : (p' : ℕ) = q
      · rw [Fin.ext hpq]
      · exact (hrec p' hp1 (by omega)).le
    · have hrec' := hrec
      unfold Rec at hrec'
      push_neg at hrec'
      obtain ⟨p'', h1, h2, h3⟩ := hrec'
      have hq1 : 0 < (q : ℕ) := by omega
      let q' : Fin n := ⟨q - 1, by omega⟩
      have hreg := hR.reg q q' (by simp only [q']; omega)
        (by simp only [q']; have := hR.lt_hi q; omega)
      obtain ⟨s1, s2, s3⟩ := rs_spec (w := w) hR q'
      have hrs : rs lo w q = rs lo w q' := by
        refine rs_eq hR (by rw [← hreg.1]; exact s1) (by simp only [q'] at s2 ⊢; omega) s3 ?_
        intro l hl1 hl2 hl3
        by_cases hlq : (l : ℕ) = q
        · exact hrec (by rw [← Fin.ext hlq]; exact hl3)
        · have := le_rs hR (p := q') (q := l) (by rw [hreg.1]; omega)
            (by simp only [q']; omega) hl3
          omega
      have ih' := ih (q - 1) (by omega) q' rfl
      rw [hrs]
      by_cases hpq : (p' : ℕ) = q
      · rw [Fin.ext hpq]
        exact (ih' p'' (by rw [hreg.1]; exact h1) (by simp only [q']; omega)).trans h3
      · exact ih' p' (by rw [hreg.1]; exact hp1) (by simp only [q']; omega)

theorem min_seg (hR : RegOK lo hi) {p q : Fin n} (h1 : lo q = lo p) (h2 : rs lo w q = rs lo w p) :
    w (rs lo w p) ≤ w q := by
  rw [← h2]
  exact runmin hR _ q rfl q (hR.lo_le q) le_rfl

theorem foata_apply (p : Fin n) : foata lo hi w (w p) = w (nu lo hi w p) := by
  unfold foata
  simp [Perm.mul_apply]

theorem mem_cyc {π : Perm (Fin n)} {a b : Fin n} : b ∈ L4HBridge.cyc π a ↔ π.SameCycle a b := by
  classical
  unfold L4HBridge.cyc
  simp only [mem_filter, mem_univ, true_and]
  exact L4HBridge.exists_fin_pow_iff π a b

theorem sameCycle_foata (hR : RegOK lo hi) (p l : Fin n) :
    (foata lo hi w).SameCycle (w p) l ↔ lo (w⁻¹ l) = lo p ∧ rs lo w (w⁻¹ l) = rs lo w p := by
  unfold foata
  rw [sameCycle_conj, pinv_app]
  exact sameCycle_nu hR p (w⁻¹ l)

theorem isCycMin_foata (hR : RegOK lo hi) (p : Fin n) :
    L4HBridge.IsCycMin (foata lo hi w) (w p) ↔ Rec lo w p := by
  unfold L4HBridge.IsCycMin
  constructor
  · intro h
    have hm := h (w (rs lo w p)) (mem_cyc.2 ((sameCycle_foata hR p _).2
      (by simp only [pinv_app]; exact ⟨lo_rs hR p, rs_self hR (rs_spec hR p).2.2⟩)))
    have hm2 := min_seg (w := w) hR (p := p) (q := p) rfl rfl
    have he : w p = w (rs lo w p) := le_antisymm hm hm2
    have := w.injective he
    rw [this]
    exact (rs_spec hR p).2.2
  · intro h l hl
    have hs := (sameCycle_foata hR p l).1 (mem_cyc.1 hl)
    have := min_seg (w := w) hR hs.1 hs.2
    rw [rs_self hR h, papp_inv] at this
    exact this

theorem card_cyc_foata (hR : RegOK lo hi) (p : Fin n) :
    (L4HBridge.cyc (foata lo hi w) (w p)).card =
      (univ.filter fun q : Fin n => lo q = lo p ∧ rs lo w q = rs lo w p).card := by
  classical
  have he : L4HBridge.cyc (foata lo hi w) (w p) =
      (univ.filter fun q : Fin n => lo q = lo p ∧ rs lo w q = rs lo w p).map w.toEmbedding := by
    ext l
    rw [mem_cyc, sameCycle_foata hR, mem_map]
    constructor
    · intro h
      exact ⟨w⁻¹ l, by simpa using h, by simp⟩
    · rintro ⟨q, hq, rfl⟩
      simpa using hq
  rw [he, card_map]

theorem inj_rec (hR : RegOK lo hi) {w1 w2 : Perm (Fin n)}
    (H : ∀ l, lo (w1⁻¹ l) = lo (w2⁻¹ l)) (hf : foata lo hi w1 = foata lo hi w2) (p : Fin n)
    (IH : ∀ q : Fin n, (q : ℕ) < p → w1 q = w2 q) (r2 : Rec lo w2 p) (hne : w1 p ≠ w2 p) :
    w2 p < w1 p := by
  set r := w1⁻¹ (w2 p) with hr
  have hlo : lo r = lo p := by rw [hr, H]; simp
  have hw : w1 r = w2 p := by rw [hr]; simp
  have hmin := (isCycMin_foata (w := w2) hR p).2 r2
  rw [← hf, ← hw] at hmin
  have r1 := (isCycMin_foata (w := w1) hR r).1 hmin
  rcases lt_trichotomy (r : ℕ) p with hlt | heq | hgt
  · have := IH r hlt
    rw [hw] at this
    have := w2.injective this
    rw [this] at hlt
    omega
  · rw [Fin.ext heq] at hw
    exact absurd hw hne
  · have := r1 p (by rw [hlo]; exact hR.lo_le p) hgt
    rw [hw] at this
    exact this

theorem inj_nonrec (hR : RegOK lo hi) {w1 w2 : Perm (Fin n)}
    (hf : foata lo hi w1 = foata lo hi w2) (p : Fin n)
    (IH : ∀ q : Fin n, (q : ℕ) < p → w1 q = w2 q) (n1 : ¬ Rec lo w1 p) : w1 p = w2 p := by
  have hlt : lo p < (p : ℕ) := by
    by_contra h
    exact n1 (rec_of_lo hR (le_antisymm (hR.lo_le p) (by omega)).symm)
  obtain ⟨p', hp'⟩ : ∃ p' : Fin n, (p' : ℕ) = p - 1 := ⟨⟨p - 1, by omega⟩, rfl⟩
  have hreg := hR.reg p p' (by omega) (by have := hR.lt_hi p; omega)
  have hph : (p : ℕ) < hi p' := by rw [hreg.2]; exact hR.lt_hi p
  have hp1 : (p : ℕ) = p' + 1 := by omega
  have e1 : nu lo hi w1 p' = p := nu_cont hR hp1 hph n1
  have hpp : w1 p' = w2 p' := IH p' (by omega)
  have f1 : foata lo hi w1 (w1 p') = w1 p := by rw [foata_apply, e1]
  by_cases r2 : Rec lo w2 p
  · have e2 : nu lo hi w2 p' = rs lo w2 p' := nu_wrap hR (fun q hq hqh => by
      rw [Fin.ext (show (q : ℕ) = p by omega)]; exact r2)
    have f2 : foata lo hi w2 (w2 p') = w2 (rs lo w2 p') := by rw [foata_apply, e2]
    have hle := (rs_spec (w := w2) hR p').2.1
    have hrr : w1 (rs lo w2 p') = w2 (rs lo w2 p') := IH _ (by omega)
    rw [hf, hpp, f2, ← hrr] at f1
    have := congrArg Fin.val (w1.injective f1)
    omega
  · have e2 : nu lo hi w2 p' = p := nu_cont hR hp1 hph r2
    have f2 : foata lo hi w2 (w2 p') = w2 p := by rw [foata_apply, e2]
    rw [hf, hpp, f2] at f1
    exact f1.symm

/-- The word is recovered from its permutation once the regions of all labels are known. -/
theorem foata_inj (hR : RegOK lo hi) {w1 w2 : Perm (Fin n)}
    (H : ∀ l, lo (w1⁻¹ l) = lo (w2⁻¹ l)) (hf : foata lo hi w1 = foata lo hi w2) : w1 = w2 := by
  have key : ∀ m : ℕ, ∀ p : Fin n, (p : ℕ) = m → w1 p = w2 p := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro p hpm
      have IH : ∀ q : Fin n, (q : ℕ) < p → w1 q = w2 q := fun q hq => ih q (by omega) q rfl
      by_cases n1 : Rec lo w1 p
      · by_cases n2 : Rec lo w2 p
        · by_contra hne
          have a := inj_rec hR H hf p IH n2 hne
          have b := inj_rec hR (fun l => (H l).symm) hf.symm p (fun q hq => (IH q hq).symm) n1
            (Ne.symm hne)
          exact lt_asymm a b
        · exact (inj_nonrec hR hf.symm p (fun q hq => (IH q hq).symm) n2).symm
      · exact inj_nonrec hR hf p IH n1
  ext p
  rw [key p p rfl]

end Lemmas

end L4HZero
