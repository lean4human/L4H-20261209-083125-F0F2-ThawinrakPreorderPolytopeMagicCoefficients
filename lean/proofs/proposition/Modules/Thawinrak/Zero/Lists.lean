import Target
import Thawinrak.Zero.Word

/-
Bridge for the Lean4Human preorder-polytope target of Thawinrak Problem 6.4, written for this
submission. The target counts with lists; these lemmas turn its list lengths and list sums into
finite-set cardinalities and sums.
-/

namespace L4HZero

open Finset

theorem filter_sum_ite {α : Type*} (L : List α) (b : α → Bool) (f : α → ℕ) :
    ((L.filter b).map f).sum = (L.map fun a => if b a = true then f a else 0).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    by_cases h : b a = true
    · simp [List.filter_cons, h, ih]
    · simp [List.filter_cons, h, ih]

theorem length_eq_sum_one {α : Type*} (L : List α) : L.length = (L.map fun _ => (1 : ℕ)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.length_cons, List.map_cons, List.sum_cons, ← ih, add_comm]

section Full
variable {α : Type*} [Fintype α] [DecidableEq α] {L : List α}

theorem sum_full (hn : L.Nodup) (hm : ∀ a, a ∈ L) (g : α → ℕ) : (L.map g).sum = ∑ a, g a := by
  rw [← List.sum_toFinset g hn]
  congr 1
  ext a
  simp [hm a]

theorem sum_filter_full (hn : L.Nodup) (hm : ∀ a, a ∈ L) (b : α → Bool) (g : α → ℕ) :
    ((L.filter b).map g).sum = ∑ a ∈ univ.filter (fun a => b a = true), g a := by
  rw [filter_sum_ite, sum_full hn hm, sum_filter]

theorem length_filter_full (hn : L.Nodup) (hm : ∀ a, a ∈ L) (b : α → Bool) :
    (L.filter b).length = (univ.filter fun a => b a = true).card := by
  rw [length_eq_sum_one, sum_filter_full hn hm, card_eq_sum_ones]

end Full

theorem mem_vectors (d : ℕ) : ∀ (n : ℕ) (f : Fin n → Fin d), f ∈ thawinrakVectors d n
  | 0, f => by
    simp only [thawinrakVectors, List.mem_singleton]
    funext i
    exact i.elim0
  | n + 1, f => by
    simp only [thawinrakVectors]
    rw [List.mem_flatMap]
    refine ⟨f 0, List.mem_finRange _, ?_⟩
    rw [List.mem_map]
    refine ⟨fun i => f i.succ, mem_vectors d n _, ?_⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem nodup_vectors (d : ℕ) : ∀ n : ℕ, (thawinrakVectors d n).Nodup
  | 0 => by simp [thawinrakVectors]
  | n + 1 => by
    simp only [thawinrakVectors]
    rw [List.nodup_flatMap]
    refine ⟨fun head _ => List.Nodup.map ?_ (nodup_vectors d n), ?_⟩
    · intro t1 t2 h
      funext i
      have := congrFun h i.succ
      simpa using this
    · refine List.Nodup.pairwise_of_forall_ne (List.nodup_finRange d) ?_
      intro a _ b _ hab
      simp only [Function.onFun]
      intro f hf1 hf2
      rw [List.mem_map] at hf1 hf2
      obtain ⟨t1, _, rfl⟩ := hf1
      obtain ⟨t2, _, h⟩ := hf2
      have := congrFun h 0
      simp only [Fin.cases_zero] at this
      exact hab this.symm

theorem sum_finRange_filter {n : ℕ} (b : Fin n → Bool) (g : Fin n → ℕ) :
    (((List.finRange n).filter b).map g).sum = ∑ a ∈ univ.filter (fun a => b a = true), g a :=
  sum_filter_full (List.nodup_finRange n) List.mem_finRange b g

theorem length_finRange_filter {n : ℕ} (b : Fin n → Bool) :
    ((List.finRange n).filter b).length = (univ.filter fun a => b a = true).card :=
  length_filter_full (List.nodup_finRange n) List.mem_finRange b

theorem sum_finRange {n : ℕ} (g : Fin n → ℕ) : ((List.finRange n).map g).sum = ∑ a, g a :=
  sum_full (List.nodup_finRange n) List.mem_finRange g

theorem length_vectors_filter (d n : ℕ) (b : (Fin n → Fin d) → Bool) :
    ((thawinrakVectors d n).filter b).length = (univ.filter fun f => b f = true).card :=
  length_filter_full (nodup_vectors d n) (mem_vectors d n) b

theorem sum_vectors (d n : ℕ) (g : (Fin n → Fin d) → ℕ) :
    ((thawinrakVectors d n).map g).sum = ∑ f, g f :=
  sum_full (nodup_vectors d n) (mem_vectors d n) g

theorem sum_vectors_filter (d n : ℕ) (b : (Fin n → Fin d) → Bool) (g : (Fin n → Fin d) → ℕ) :
    (((thawinrakVectors d n).filter b).map g).sum = ∑ f ∈ univ.filter (fun f => b f = true), g f :=
  sum_filter_full (nodup_vectors d n) (mem_vectors d n) b g

theorem prod_range_succ_eq : ∀ n : ℕ, ((List.range n).map fun j => j + 1).prod = n.factorial
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.prod_append, prod_range_succ_eq n,
      Nat.factorial_succ]
    simp [mul_comm]

theorem sum_finRange_succ {n : ℕ} (f : ℕ → ℕ) :
    ((List.finRange (n + 1)).map fun i => f i.val).sum = ∑ i ∈ range (n + 1), f i := by
  rw [sum_finRange (fun i : Fin (n + 1) => f i.val), Fin.sum_univ_eq_sum_range]

theorem blockStart_eq {n : ℕ} (s : Fin n → Fin (n + 1)) (x : Fin n) :
    thawinrakBlockStart s x = bst (fun y => (s y).val) x := by
  unfold thawinrakBlockStart bst
  rw [sum_finRange_filter]
  apply sum_congr _ (fun _ _ => rfl)
  apply filter_congr
  intro y _
  exact decide_eq_true_iff

theorem inTail_iff {n : ℕ} (s : Fin n → Fin (n + 1)) (x j : Fin n) :
    thawinrakInTail s x j ↔
      InBlk (fun y => (s y).val) x j ∧ bst (fun y => (s y).val) x + 2 ≤ j := by
  unfold thawinrakInTail InBlk
  rw [blockStart_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨by omega, h2⟩, h1⟩
  · rintro ⟨⟨_, h2⟩, h1⟩
    exact ⟨h1, h2⟩

end L4HZero
