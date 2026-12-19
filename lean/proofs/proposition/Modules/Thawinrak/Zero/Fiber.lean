import Thawinrak.Zero.Hall

/-
Bridge for the Lean4Human preorder-polytope target of Thawinrak Problem 6.4, written for this
submission. Positions and labels fall into classes: the first, second or remaining places of a
block, or no block. Each class has as many positions as labels.
-/

namespace L4HZero

open Finset Equiv Equiv.Perm L4HBridge

variable {n : ℕ}

/-- Which of the three parts of its block a position lies in. -/
def kidx (b p : ℕ) : Fin 3 := if p = b then 0 else if p = b + 1 then 1 else 2

noncomputable def posCls (sz : Fin n → ℕ) (p : Fin n) : Option (Fin n × Fin 3) :=
  (pblk sz p).map fun x => (x, kidx (bst sz x) p)

open Classical in
noncomputable def lidx (o : Own n) (d : Fin n → Option (Fin n)) (x l : Fin n) : Fin 3 :=
  if IsLeastL o x l then 0 else if d x = some l then 1 else 2

noncomputable def labCls (o : Own n) (d : Fin n → Option (Fin n)) (l : Fin n) :
    Option (Fin n × Fin 3) :=
  match o l with
  | some (Sum.inl x) => some (x, lidx o d x l)
  | _ => none

section Pos
variable {sz : Fin n → ℕ}

theorem posCls_some {p x : Fin n} {k : Fin 3} :
    posCls sz p = some (x, k) ↔ InBlk sz x p ∧ kidx (bst sz x) p = k := by
  unfold posCls
  constructor
  · intro h
    rcases hp : pblk sz p with _ | y
    · rw [hp] at h
      exact absurd h (by simp)
    · rw [hp] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, hk⟩ := h
      exact ⟨pblk_some_iff.1 hp, hk⟩
  · rintro ⟨hb, hk⟩
    rw [pblk_eq_some hb, Option.map_some, hk]

theorem posCls_none {p : Fin n} : posCls sz p = none ↔ tot sz ≤ p := by
  unfold posCls
  rw [Option.map_eq_none_iff]
  constructor
  · intro h
    rcases inBlk_or_tot (sz := sz) p with ⟨x, hx⟩ | hp
    · rw [pblk_eq_some hx] at h
      exact absurd h (by simp)
    · exact hp
  · exact pblk_eq_none

theorem card_pos_iv (hle : tot sz ≤ n) (x : Fin n) (k : Fin 3) (a b : ℕ)
    (hb : b ≤ bst sz x + sz x) (h : ∀ p : ℕ, (InBlk sz x p ∧ kidx (bst sz x) p = k) ↔ (a ≤ p ∧ p < b)) :
    (univ.filter fun p : Fin n => posCls sz p = some (x, k)).card = b - a := by
  have := bst_add_le_tot (sz := sz) x
  rw [← card_Ico_fin (n := n) (a := a) (b := b) (by omega)]
  congr 1
  apply filter_congr
  intro p _
  rw [posCls_some]
  exact h p

theorem card_pos_some (hS : SzOK sz) (x : Fin n) (k : Fin 3) :
    (univ.filter fun p : Fin n => posCls sz p = some (x, k)).card =
      if k = 2 then sz x - 2 else if 0 < sz x then 1 else 0 := by
  have hle := hS.le
  rcases hS.two x with h0 | h2
  · rw [card_pos_iv hle x k (bst sz x) (bst sz x) (by omega) (fun p => by unfold InBlk; omega)]
    split_ifs <;> omega
  · have key : ∀ k : Fin 3, k ≠ 2 → k ≠ 1 → k = 0 := by decide
    by_cases hk2 : k = 2
    · subst hk2
      rw [card_pos_iv hle x 2 (bst sz x + 2) (bst sz x + sz x) (by omega) (fun p => by
        unfold InBlk kidx; split_ifs <;> simp <;> omega), if_pos rfl]
      omega
    · by_cases hk1 : k = 1
      · subst hk1
        rw [card_pos_iv hle x 1 (bst sz x + 1) (bst sz x + 2) (by omega) (fun p => by
          unfold InBlk kidx; split_ifs <;> simp <;> omega), if_neg (by decide), if_pos (by omega)]
        omega
      · rw [key k hk2 hk1]
        rw [card_pos_iv hle x 0 (bst sz x) (bst sz x + 1) (by omega) (fun p => by
          unfold InBlk kidx; split_ifs <;> simp <;> omega), if_neg (by decide), if_pos (by omega)]
        omega

theorem card_pos_none (hle : tot sz ≤ n) :
    (univ.filter fun p : Fin n => posCls sz p = none).card = n - tot sz := by
  rw [← card_Ico_fin (n := n) (a := tot sz) (b := n) le_rfl]
  congr 1
  apply filter_congr
  intro p _
  rw [posCls_none]
  exact ⟨fun h => ⟨h, p.isLt⟩, fun h => h.1⟩

end Pos

section Lab
variable {o : Own n} {d : Fin n → Option (Fin n)}

theorem labCls_some (hno : ∀ l J, o l ≠ some (Sum.inr J)) {l x : Fin n} {k : Fin 3} :
    labCls o d l = some (x, k) ↔ o l = some (Sum.inl x) ∧ lidx o d x l = k := by
  unfold labCls
  rcases h : o l with _ | (y | J)
  · simp
  · simp only [Option.some.injEq, Prod.mk.injEq, Sum.inl.injEq]
    constructor
    · rintro ⟨rfl, hk⟩
      exact ⟨rfl, hk⟩
    · rintro ⟨rfl, hk⟩
      exact ⟨rfl, hk⟩
  · exact absurd h (hno l J)

theorem labCls_none (hno : ∀ l J, o l ≠ some (Sum.inr J)) {l : Fin n} :
    labCls o d l = none ↔ o l = none := by
  unfold labCls
  rcases h : o l with _ | (y | J)
  · simp
  · simp
  · exact absurd h (hno l J)

theorem lidx_zero {x l : Fin n} : lidx o d x l = 0 ↔ IsLeastL o x l := by
  unfold lidx
  split_ifs with h1 h2 <;> simp_all

theorem lidx_one {x l : Fin n} : lidx o d x l = 1 ↔ ¬ IsLeastL o x l ∧ d x = some l := by
  unfold lidx
  split_ifs with h1 h2 <;> simp_all

theorem lidx_two {x l : Fin n} : lidx o d x l = 2 ↔ ¬ IsLeastL o x l ∧ d x ≠ some l := by
  unfold lidx
  split_ifs with h1 h2 <;> simp_all

theorem fiber_mem {x l : Fin n} (h : o l = some (Sum.inl x)) :
    l ∈ univ.filter fun l => o l = some (Sum.inl x) := by
  simp [h]

theorem pSize_eq_card (x : Fin n) :
    pSize o x = (univ.filter fun l => o l = some (Sum.inl x)).card := rfl

theorem exists_least {x : Fin n} (hx : 0 < pSize o x) : ∃ a, IsLeastL o x a := by
  rw [pSize_eq_card, card_pos] at hx
  refine ⟨_, (mem_filter.1 (min'_mem _ hx)).2, fun other ho => min'_le _ _ (fiber_mem ho)⟩

theorem least_unique {x a b : Fin n} (ha : IsLeastL o x a) (hb : IsLeastL o x b) : a = b :=
  le_antisymm (ha.2 b hb.1) (hb.2 a ha.1)

theorem pos_of_owner {x l : Fin n} (h : o l = some (Sum.inl x)) : 0 < pSize o x := by
  rw [pSize_eq_card, card_pos]
  exact ⟨l, fiber_mem h⟩

end Lab

end L4HZero
