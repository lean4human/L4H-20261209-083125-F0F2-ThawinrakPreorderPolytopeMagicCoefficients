import Thawinrak.Bridge.Assembly

/-
Bridge for the Lean4Human preorder-polytope target of Thawinrak Problem 6.4 (the v = 0 case of
the preorder-filter target), written for this submission. Positions split into consecutive
regions. Inside a region a word opens a cycle at each record minimum; this gives a permutation of
the positions whose cycles are the runs between consecutive records (a Foata-type map).
-/

namespace L4HZero

open Finset Equiv Equiv.Perm

variable {n : ℕ}

/-- Regions are intervals `[lo p, hi p)` containing `p`; every point of an interval names it. -/
structure RegOK (lo hi : Fin n → ℕ) : Prop where
  lo_le : ∀ p : Fin n, lo p ≤ p
  lt_hi : ∀ p : Fin n, (p : ℕ) < hi p
  hi_le : ∀ p : Fin n, hi p ≤ n
  reg : ∀ p q : Fin n, lo p ≤ q → (q : ℕ) < hi p → lo q = lo p ∧ hi q = hi p

section Defs
variable (lo hi : Fin n → ℕ) (w : Perm (Fin n))

/-- A record minimum: smaller than every earlier position of its region. -/
def Rec (p : Fin n) : Prop := ∀ q : Fin n, lo p ≤ q → (q : ℕ) < p → w p < w q

open Classical in
noncomputable def rsSet (p : Fin n) : Finset (Fin n) :=
  univ.filter fun q : Fin n => lo p ≤ q ∧ (q : ℕ) ≤ p ∧ Rec lo w q

open Classical in
/-- The last record at or before a position, inside its region. -/
noncomputable def rs (p : Fin n) : Fin n :=
  if h : (rsSet lo w p).Nonempty then (rsSet lo w p).max' h else p

def nxt (p : Fin n) : Fin n := if h : (p : ℕ) + 1 < n then ⟨p + 1, h⟩ else p

open Classical in
/-- Continue the run, or close it by returning to its record. -/
noncomputable def nuF (p : Fin n) : Fin n :=
  if (p : ℕ) + 1 < hi p ∧ ¬ Rec lo w (nxt p) then nxt p else rs lo w p

open Classical in
noncomputable def nu : Perm (Fin n) :=
  if h : Function.Injective (nuF lo hi w) then
    Equiv.ofBijective _ (Finite.injective_iff_bijective.mp h)
  else 1

/-- The permutation of labels read off the word. -/
noncomputable def foata : Perm (Fin n) := w * nu lo hi w * w⁻¹

end Defs

section Lemmas
variable {lo hi : Fin n → ℕ} {w : Perm (Fin n)}

theorem pinv_app (w : Perm (Fin n)) (x : Fin n) : w⁻¹ (w x) = x := w.symm_apply_apply x

theorem papp_inv (w : Perm (Fin n)) (x : Fin n) : w (w⁻¹ x) = x := w.apply_symm_apply x

theorem mem_rsSet {p q : Fin n} : q ∈ rsSet lo w p ↔ lo p ≤ q ∧ (q : ℕ) ≤ p ∧ Rec lo w q := by
  classical
  unfold rsSet
  simp

def loF (hR : RegOK lo hi) (p : Fin n) : Fin n := ⟨lo p, lt_of_le_of_lt (hR.lo_le p) p.isLt⟩

theorem lo_loF (hR : RegOK lo hi) (p : Fin n) : lo (loF hR p) = lo p :=
  (hR.reg p (loF hR p) le_rfl (lt_of_le_of_lt (hR.lo_le p) (hR.lt_hi p))).1

theorem same_hi (hR : RegOK lo hi) {p q : Fin n} (h : lo q = lo p) : hi q = hi p := by
  have h1 := hR.reg p (loF hR p) le_rfl (lt_of_le_of_lt (hR.lo_le p) (hR.lt_hi p))
  have h2 := hR.reg q (loF hR p) (by simp [loF, h])
    (by simp only [loF]; rw [← h]; exact lt_of_le_of_lt (hR.lo_le q) (hR.lt_hi q))
  rw [← h1.2, ← h2.2]

theorem rec_of_lo (hR : RegOK lo hi) {p : Fin n} (h : (p : ℕ) = lo p) : Rec lo w p := by
  intro q hq1 hq2
  omega

theorem rsSet_nonempty (hR : RegOK lo hi) (p : Fin n) : (rsSet lo w p).Nonempty := by
  refine ⟨loF hR p, mem_rsSet.2 ⟨le_rfl, hR.lo_le p, rec_of_lo hR ?_⟩⟩
  show lo p = lo (loF hR p)
  exact (lo_loF hR p).symm

theorem rs_mem (hR : RegOK lo hi) (p : Fin n) : rs lo w p ∈ rsSet lo w p := by
  unfold rs
  rw [dif_pos (rsSet_nonempty hR p)]
  exact max'_mem _ _

theorem rs_spec (hR : RegOK lo hi) (p : Fin n) :
    lo p ≤ rs lo w p ∧ (rs lo w p : ℕ) ≤ p ∧ Rec lo w (rs lo w p) :=
  mem_rsSet.1 (rs_mem hR p)

theorem le_rs (hR : RegOK lo hi) {p q : Fin n} (h1 : lo p ≤ q) (h2 : (q : ℕ) ≤ p)
    (h3 : Rec lo w q) : (q : ℕ) ≤ rs lo w p := by
  have h : q ≤ rs lo w p := by
    unfold rs
    rw [dif_pos (rsSet_nonempty hR p)]
    exact le_max' _ _ (mem_rsSet.2 ⟨h1, h2, h3⟩)
  exact h

theorem lo_rs (hR : RegOK lo hi) (p : Fin n) : lo (rs lo w p) = lo p := by
  obtain ⟨h1, h2, _⟩ := rs_spec (w := w) hR p
  exact (hR.reg p _ h1 (lt_of_le_of_lt h2 (hR.lt_hi p))).1

theorem rs_eq (hR : RegOK lo hi) {p r : Fin n} (h1 : lo p ≤ r) (h2 : (r : ℕ) ≤ p)
    (hr : Rec lo w r) (h3 : ∀ l : Fin n, (r : ℕ) < l → (l : ℕ) ≤ p → ¬ Rec lo w l) :
    rs lo w p = r := by
  obtain ⟨s1, s2, s3⟩ := rs_spec (w := w) hR p
  have hle := le_rs hR h1 h2 hr
  apply Fin.ext
  by_contra hne
  exact h3 _ (by omega) s2 s3

theorem rs_self (hR : RegOK lo hi) {p : Fin n} (h : Rec lo w p) : rs lo w p = p :=
  rs_eq hR (hR.lo_le p) le_rfl h (fun _ h1 h2 => absurd h2 (by omega))

theorem nuF_cases (hR : RegOK lo hi) (p : Fin n) :
    ((p : ℕ) + 1 < hi p ∧ (nuF lo hi w p : ℕ) = p + 1 ∧ ¬ Rec lo w (nuF lo hi w p)) ∨
    (nuF lo hi w p = rs lo w p ∧
      ∀ q : Fin n, (q : ℕ) = p + 1 → (q : ℕ) < hi p → Rec lo w q) := by
  classical
  by_cases h : (p : ℕ) + 1 < hi p ∧ ¬ Rec lo w (nxt p)
  · left
    have hn : (p : ℕ) + 1 < n := lt_of_lt_of_le h.1 (hR.hi_le p)
    have hx : nxt p = ⟨p + 1, hn⟩ := by unfold nxt; rw [dif_pos hn]
    have he : nuF lo hi w p = nxt p := by unfold nuF; rw [if_pos h]
    rw [he]
    exact ⟨h.1, by rw [hx], h.2⟩
  · right
    have he : nuF lo hi w p = rs lo w p := by unfold nuF; rw [if_neg h]
    refine ⟨he, fun q hq hqh => ?_⟩
    by_contra hc
    apply h
    have hn : (p : ℕ) + 1 < n := lt_of_lt_of_le (by omega) (hR.hi_le p)
    have hx : nxt p = q := by unfold nxt; rw [dif_pos hn]; exact Fin.ext hq.symm
    exact ⟨by omega, hx ▸ hc⟩

theorem nuF_injective (hR : RegOK lo hi) : Function.Injective (nuF lo hi w) := by
  intro p1 p2 he
  rcases nuF_cases (w := w) hR p1 with ⟨h1, v1, r1⟩ | ⟨e1, s1⟩ <;>
    rcases nuF_cases (w := w) hR p2 with ⟨h2, v2, r2⟩ | ⟨e2, s2⟩
  · apply Fin.ext
    have := congrArg Fin.val he
    omega
  · exact absurd (by rw [he, e2]; exact (rs_spec hR p2).2.2) r1
  · exact absurd (by rw [← he, e1]; exact (rs_spec hR p1).2.2) r2
  · have hrs : rs lo w p1 = rs lo w p2 := by rw [← e1, ← e2, he]
    have hlo : lo p1 = lo p2 := by rw [← lo_rs (w := w) hR p1, ← lo_rs (w := w) hR p2, hrs]
    have hhi : hi p1 = hi p2 := same_hi hR hlo
    have key : ∀ {a b : Fin n}, lo a = lo b → hi a = hi b → rs lo w a = rs lo w b →
        (∀ q : Fin n, (q : ℕ) = a + 1 → (q : ℕ) < hi a → Rec lo w q) → (a : ℕ) < b → False := by
      intro a b hl hh hr sa hab
      have hq : (a : ℕ) + 1 < n := lt_of_le_of_lt hab b.isLt
      have hrec := sa ⟨a + 1, hq⟩ rfl (by rw [hh]; exact lt_of_le_of_lt hab (hR.lt_hi b))
      have hle := le_rs (q := ⟨a + 1, hq⟩) hR (p := b) (by simp only; rw [← hl]; have := hR.lo_le a; omega)
        (by simp only; omega) hrec
      have := (rs_spec (w := w) hR a).2.1
      rw [hr] at this
      simp only at hle
      omega
    rcases lt_trichotomy (p1 : ℕ) p2 with hlt | heq | hgt
    · exact (key hlo hhi hrs s1 hlt).elim
    · exact Fin.ext heq
    · exact (key hlo.symm hhi.symm hrs.symm s2 hgt).elim

theorem nu_apply (hR : RegOK lo hi) (p : Fin n) : nu lo hi w p = nuF lo hi w p := by
  unfold nu
  rw [dif_pos (nuF_injective hR)]
  rfl

theorem nu_cont (hR : RegOK lo hi) {p q : Fin n} (hq : (q : ℕ) = p + 1) (hqh : (q : ℕ) < hi p)
    (hn : ¬ Rec lo w q) : nu lo hi w p = q := by
  rw [nu_apply hR]
  rcases nuF_cases (w := w) hR p with ⟨_, v, _⟩ | ⟨_, s⟩
  · exact Fin.ext (by omega)
  · exact absurd (s q hq hqh) hn

theorem nu_wrap (hR : RegOK lo hi) {p : Fin n}
    (h : ∀ q : Fin n, (q : ℕ) = p + 1 → (q : ℕ) < hi p → Rec lo w q) : nu lo hi w p = rs lo w p := by
  rw [nu_apply hR]
  rcases nuF_cases (w := w) hR p with ⟨h1, v, r⟩ | ⟨e, _⟩
  · exact absurd (h _ v (by omega)) r
  · exact e

theorem nu_seg (hR : RegOK lo hi) (p : Fin n) :
    lo (nu lo hi w p) = lo p ∧ rs lo w (nu lo hi w p) = rs lo w p := by
  rw [nu_apply hR]
  obtain ⟨s1, s2, s3⟩ := rs_spec (w := w) hR p
  rcases nuF_cases (w := w) hR p with ⟨h1, v, r⟩ | ⟨e, _⟩
  · have hreg := hR.reg p (nuF lo hi w p) (by have := hR.lo_le p; omega) (by omega)
    refine ⟨hreg.1, rs_eq hR (by rw [hreg.1]; exact s1) (by omega) s3 ?_⟩
    intro l hl1 hl2 hl3
    by_cases hlq : (l : ℕ) = nuF lo hi w p
    · exact r (by rw [← Fin.ext hlq]; exact hl3)
    · have := le_rs hR (p := p) (q := l) (by omega) (by omega) hl3
      omega
  · rw [e]
    exact ⟨lo_rs hR p, rs_self hR s3⟩

theorem nu_pow_seg (hR : RegOK lo hi) (p : Fin n) (k : ℕ) :
    lo ((nu lo hi w ^ k) p) = lo p ∧ rs lo w ((nu lo hi w ^ k) p) = rs lo w p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply]
    obtain ⟨a, b⟩ := nu_seg (w := w) hR ((nu lo hi w ^ k) p)
    exact ⟨a.trans ih.1, b.trans ih.2⟩

end Lemmas

end L4HZero
