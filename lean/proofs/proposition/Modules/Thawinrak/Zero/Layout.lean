import Thawinrak.Zero.FoataCyc

/-
Bridge for the Lean4Human preorder-polytope target of Thawinrak Problem 6.4, written for this
submission. Blocks of given sizes sit one after another in increasing order of their names and
the unused positions follow them. The first position, the second position and the tail of each
block, together with the unused positions, are the regions of the Foata-type map.
-/

namespace L4HZero

open Finset

variable {n : ℕ}

section Defs
variable (sz : Fin n → ℕ)

/-- The first position of a block: the total size of the blocks with smaller names. -/
def bst (x : Fin n) : ℕ := ∑ y ∈ univ.filter (fun y => y < x), sz y

def tot : ℕ := ∑ y, sz y

def InBlk (x : Fin n) (p : ℕ) : Prop := bst sz x ≤ p ∧ p < bst sz x + sz x

instance InBlk.dec (x : Fin n) (p : ℕ) : Decidable (InBlk sz x p) :=
  inferInstanceAs (Decidable (_ ∧ _))

structure SzOK : Prop where
  two : ∀ x, sz x = 0 ∨ 2 ≤ sz x
  le : tot sz ≤ n

open Classical in
/-- The block containing a position, if any. -/
noncomputable def pblk (p : ℕ) : Option (Fin n) :=
  if h : ∃ x, InBlk sz x p then some h.choose else none

/-- The first position of the region of a position. -/
noncomputable def loR (p : Fin n) : ℕ :=
  match pblk sz p with
  | some x => if (p : ℕ) < bst sz x + 2 then p else bst sz x + 2
  | none => tot sz

/-- The position after the region of a position. -/
noncomputable def hiR (p : Fin n) : ℕ :=
  match pblk sz p with
  | some x => if (p : ℕ) < bst sz x + 2 then p + 1 else bst sz x + sz x
  | none => n

end Defs

variable {sz : Fin n → ℕ}

theorem bst_add_le_of_subset {x : Fin n} {s : Finset (Fin n)} (h : ∀ y, y < x → y ∈ s)
    (hx : x ∈ s) : bst sz x + sz x ≤ ∑ y ∈ s, sz y := by
  have hsub : insert x (univ.filter fun y => y < x) ⊆ s := by
    intro y hy
    rw [mem_insert, mem_filter] at hy
    rcases hy with rfl | ⟨_, hy⟩
    · exact hx
    · exact h y hy
  have hnot : x ∉ univ.filter fun y : Fin n => y < x := by simp
  calc bst sz x + sz x = ∑ y ∈ insert x (univ.filter fun y => y < x), sz y := by
        rw [sum_insert hnot, add_comm]
        rfl
    _ ≤ ∑ y ∈ s, sz y := sum_le_sum_of_subset hsub

theorem bst_add_le {x y : Fin n} (h : x < y) : bst sz x + sz x ≤ bst sz y :=
  bst_add_le_of_subset (fun z hz => by
    simp only [mem_filter, mem_univ, true_and]
    exact lt_trans hz h) (by simp only [mem_filter, mem_univ, true_and]; exact h)

theorem bst_add_le_tot (x : Fin n) : bst sz x + sz x ≤ tot sz :=
  bst_add_le_of_subset (fun z _ => mem_univ z) (mem_univ x)

theorem inBlk_unique {x y : Fin n} {p : ℕ} (hx : InBlk sz x p) (hy : InBlk sz y p) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · have := bst_add_le (sz := sz) h
    unfold InBlk at hx hy
    omega
  · exact h
  · have := bst_add_le (sz := sz) h
    unfold InBlk at hx hy
    omega

theorem not_inBlk_of_tot {x : Fin n} {p : ℕ} (h : tot sz ≤ p) : ¬ InBlk sz x p := by
  intro hx
  have := bst_add_le_tot (sz := sz) x
  unfold InBlk at hx
  omega

theorem exists_inBlk {p : ℕ} (hp : p < tot sz) : ∃ x, InBlk sz x p := by
  classical
  set U := univ.biUnion fun x : Fin n => Ico (bst sz x) (bst sz x + sz x) with hU
  have hdisj : ((univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
      fun x => Ico (bst sz x) (bst sz x + sz x) := by
    intro x _ y _ hxy
    change Disjoint (Ico (bst sz x) (bst sz x + sz x)) (Ico (bst sz y) (bst sz y + sz y))
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    rw [mem_Ico] at hq1 hq2
    exact hxy (inBlk_unique (p := q) hq1 hq2)
  have hcard : U.card = tot sz := by
    rw [hU, card_biUnion hdisj]
    simp [tot]
  have hsub : U ⊆ range (tot sz) := by
    intro q hq
    rw [hU, mem_biUnion] at hq
    obtain ⟨x, _, hx⟩ := hq
    rw [mem_Ico] at hx
    have := bst_add_le_tot (sz := sz) x
    rw [mem_range]
    omega
  have heq : U = range (tot sz) := eq_of_subset_of_card_le hsub (by rw [hcard, card_range])
  have hp' : p ∈ U := by rw [heq, mem_range]; exact hp
  rw [hU, mem_biUnion] at hp'
  obtain ⟨x, _, hx⟩ := hp'
  exact ⟨x, mem_Ico.1 hx⟩

theorem inBlk_or_tot (p : ℕ) : (∃ x, InBlk sz x p) ∨ tot sz ≤ p := by
  by_cases h : p < tot sz
  · exact Or.inl (exists_inBlk h)
  · exact Or.inr (by omega)

theorem pblk_eq_some {x : Fin n} {p : ℕ} (h : InBlk sz x p) : pblk sz p = some x := by
  have hex : ∃ y, InBlk sz y p := ⟨x, h⟩
  unfold pblk
  rw [dif_pos hex]
  exact congrArg some (inBlk_unique hex.choose_spec h)

theorem pblk_eq_none {p : ℕ} (h : tot sz ≤ p) : pblk sz p = none := by
  unfold pblk
  rw [dif_neg (fun ⟨x, hx⟩ => not_inBlk_of_tot h hx)]

theorem pblk_some_iff {x : Fin n} {p : ℕ} : pblk sz p = some x ↔ InBlk sz x p := by
  constructor
  · intro h
    rcases inBlk_or_tot (sz := sz) p with ⟨y, hy⟩ | hp
    · rw [pblk_eq_some hy] at h
      obtain rfl : y = x := Option.some.inj h
      exact hy
    · rw [pblk_eq_none hp] at h
      exact absurd h (by simp)
  · exact pblk_eq_some

theorem loR_some {x : Fin n} {p : Fin n} (h : InBlk sz x p) :
    loR sz p = if (p : ℕ) < bst sz x + 2 then (p : ℕ) else bst sz x + 2 := by
  simp only [loR, pblk_eq_some h]

theorem hiR_some {x : Fin n} {p : Fin n} (h : InBlk sz x p) :
    hiR sz p = if (p : ℕ) < bst sz x + 2 then (p : ℕ) + 1 else bst sz x + sz x := by
  simp only [hiR, pblk_eq_some h]

theorem loR_none {p : Fin n} (h : tot sz ≤ p) : loR sz p = tot sz := by
  simp only [loR, pblk_eq_none h]

theorem hiR_none {p : Fin n} (h : tot sz ≤ p) : hiR sz p = n := by
  simp only [hiR, pblk_eq_none h]

theorem regOK (hle : tot sz ≤ n) : RegOK (loR sz) (hiR sz) where
  lo_le p := by
    rcases inBlk_or_tot (sz := sz) p with ⟨x, hx⟩ | h
    · rw [loR_some hx]
      unfold InBlk at hx
      split_ifs <;> omega
    · rw [loR_none h]
      exact h
  lt_hi p := by
    rcases inBlk_or_tot (sz := sz) p with ⟨x, hx⟩ | h
    · rw [hiR_some hx]
      unfold InBlk at hx
      split_ifs <;> omega
    · rw [hiR_none h]
      exact p.isLt
  hi_le p := by
    rcases inBlk_or_tot (sz := sz) p with ⟨x, hx⟩ | h
    · rw [hiR_some hx]
      have := bst_add_le_tot (sz := sz) x
      have := p.isLt
      unfold InBlk at hx
      split_ifs <;> omega
    · rw [hiR_none h]
  reg p q h1 h2 := by
    rcases inBlk_or_tot (sz := sz) p with ⟨x, hx⟩ | h
    · rw [loR_some hx] at h1
      rw [hiR_some hx] at h2
      have hq : InBlk sz x q := by
        unfold InBlk at hx ⊢
        split_ifs at h1 h2 <;> omega
      rw [loR_some hx, hiR_some hx, loR_some hq, hiR_some hq]
      unfold InBlk at hx hq
      split_ifs at h1 h2 ⊢ <;> omega
    · rw [loR_none h] at h1
      rw [hiR_none h] at h2
      rw [loR_none h, hiR_none h, loR_none h1, hiR_none h1]
      exact ⟨rfl, rfl⟩

theorem inBlk_loR {x : Fin n} {p : Fin n} (h : InBlk sz x p) : InBlk sz x (loR sz p) := by
  rw [loR_some h]
  unfold InBlk at h ⊢
  split_ifs <;> omega

theorem pblk_of_loR {p q : Fin n} (h : loR sz p = loR sz q) : pblk sz p = pblk sz q := by
  rcases inBlk_or_tot (sz := sz) p with ⟨x, hx⟩ | hp <;>
    rcases inBlk_or_tot (sz := sz) q with ⟨y, hy⟩ | hq
  · have h1 := inBlk_loR hx
    have h2 := inBlk_loR hy
    rw [h] at h1
    rw [pblk_eq_some hx, pblk_eq_some hy, inBlk_unique h1 h2]
  · have h1 := inBlk_loR hx
    rw [h, loR_none hq] at h1
    exact absurd h1 (not_inBlk_of_tot le_rfl)
  · have h2 := inBlk_loR hy
    rw [← h, loR_none hp] at h2
    exact absurd h2 (not_inBlk_of_tot le_rfl)
  · rw [pblk_eq_none hp, pblk_eq_none hq]

theorem card_fin_filter (P : ℕ → Prop) [DecidablePred P] :
    (univ.filter fun p : Fin n => P p).card = ((range n).filter P).card := by
  rw [← card_map Fin.valEmbedding]
  congr 1
  ext m
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a.isLt, ha⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨m, h1⟩, h2, rfl⟩

theorem card_Ico_fin {a b : ℕ} (hb : b ≤ n) :
    (univ.filter fun p : Fin n => a ≤ (p : ℕ) ∧ (p : ℕ) < b).card = b - a := by
  rw [card_fin_filter (fun p => a ≤ p ∧ p < b)]
  have : (range n).filter (fun p => a ≤ p ∧ p < b) = Ico a b := by
    ext m
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [this, Nat.card_Ico]

theorem card_inBlk (hle : tot sz ≤ n) (x : Fin n) :
    (univ.filter fun p : Fin n => InBlk sz x p).card = sz x := by
  have h1 := bst_add_le_tot (sz := sz) x
  have h2 := card_Ico_fin (n := n) (a := bst sz x) (b := bst sz x + sz x) (by omega)
  rw [Nat.add_sub_cancel_left] at h2
  exact h2

end L4HZero
