import Mathlib.Init

/-- List each vector in `Fin d` of length `n` once, by its first entry and tail. -/
def thawinrakVectors (d : Nat) : (n : Nat) → List (Fin n → Fin d)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 => (List.finRange d).flatMap fun head =>
      (thawinrakVectors d n).map fun tail => Fin.cases head tail

def thawinrakIdeal {n : Nat} (τ : Fin n → Fin n → Prop) (I : Fin n → Fin 2) : Prop :=
  ∀ x y, τ x y → I y = 1 → I x = 1

/-- Count integer points of `t Qτ` by the order-ideal inequalities of §2.2.
The ideal `[n]` bounds every coordinate by `n * t`. -/
noncomputable def thawinrakEhrhartCount {n : Nat} (τ : Fin n → Fin n → Prop) (t : Nat) : Nat := by
  classical
  exact ((thawinrakVectors (n * t + 1) n).filter fun point => decide (
    ∀ I : Fin n → Fin 2, thawinrakIdeal τ I →
      let members := (List.finRange n).filter fun j => I j == 1
      (members.map fun j => (point j).val).sum ≤ t * members.length)).length

/-- The first position in a block, with blocks ordered by their names. -/
def thawinrakBlockStart {n : Nat} (sizes : Fin n → Fin (n + 1)) (x : Fin n) : Nat :=
  (((List.finRange n).filter fun y => decide (y < x)).map fun y => (sizes y).val).sum

def thawinrakInTail {n : Nat} (sizes : Fin n → Fin (n + 1)) (x j : Fin n) : Prop :=
  let start := thawinrakBlockStart sizes x
  start + 2 ≤ j.val ∧ j.val < start + (sizes x).val

/-- Open a cycle at each record minimum of the tail. This writes each cycle with
its smallest label first and lists the cycles in decreasing order of their minima. -/
def thawinrakCycleStart {n : Nat} (sizes : Fin n → Fin (n + 1))
    (word : Fin n → Fin n) (x j : Fin n) : Prop :=
  thawinrakInTail sizes x j ∧
    ∀ k, thawinrakInTail sizes x k → k < j → word j < word k

noncomputable def thawinrakCycleLength {n : Nat} (sizes : Fin n → Fin (n + 1))
    (word : Fin n → Fin n) (x j : Fin n) : Nat := by
  classical
  exact ((List.finRange n).filter fun k => decide (
    thawinrakInTail sizes x k ∧ j ≤ k ∧
      ∀ l, j < l → l ≤ k → ¬ thawinrakCycleStart sizes word x l)).length

/-- The nonempty blocks have size at least two. Their excess sizes satisfy Hall's
inequalities using the upper neighbors outside the set of nonempty block names. -/
def thawinrakSizesAdmissible {n : Nat} (τ : Fin n → Fin n → Prop)
    (sizes : Fin n → Fin (n + 1)) : Prop := by
  classical
  exact (∀ x, (sizes x).val = 0 ∨ 2 ≤ (sizes x).val) ∧
    ((List.finRange n).map fun x => (sizes x).val).sum ≤ n ∧
    ∀ A : Fin n → Fin 2, (∀ x, A x = 1 → 0 < (sizes x).val) →
      let names := (List.finRange n).filter fun x => A x == 1
      let neighbors := (List.finRange n).filter fun y => decide (
        (sizes y).val = 0 ∧ ∃ x, A x = 1 ∧ τ x y)
      (names.map fun x => (sizes x).val - 1).sum ≤ neighbors.length

/-- Use a permutation to encode the blocks and the final ordered list of unused
labels. Each block starts with its least label, followed by a distinguished label.
Only the first position of a tail cycle carries its mark, from zero to its length. -/
def thawinrakDecoration {n : Nat} (sizes : Fin n → Fin (n + 1))
    (word : Fin n → Fin n) (marks : Fin n → Fin (n + 1)) : Prop :=
  Function.Injective word ∧
    (∀ x j : Fin n, thawinrakBlockStart sizes x ≤ j.val →
      j.val < thawinrakBlockStart sizes x + (sizes x).val →
      ∃ first : Fin n, first.val = thawinrakBlockStart sizes x ∧ word first ≤ word j) ∧
    (∀ j : Fin n, (∀ x, ¬ thawinrakCycleStart sizes word x j) → marks j = 0) ∧
    ∀ x j, thawinrakCycleStart sizes word x j →
      (marks j).val ≤ thawinrakCycleLength sizes word x j

def thawinrakStatistic {n : Nat} (sizes marks : Fin n → Fin (n + 1)) : Nat :=
  ((List.finRange n).filter fun x => decide (0 < (sizes x).val)).length +
    ((List.finRange n).map fun j => (marks j).val).sum

noncomputable def thawinrakObjectCount {n : Nat} (τ : Fin n → Fin n → Prop) (i : Nat) : Nat := by
  classical
  exact (((thawinrakVectors (n + 1) n).filter fun sizes =>
    decide (thawinrakSizesAdmissible τ sizes)).map fun sizes =>
      ((thawinrakVectors n n).map fun word =>
        ((thawinrakVectors (n + 1) n).filter fun marks => decide (
          thawinrakDecoration sizes word marks ∧ thawinrakStatistic sizes marks = i)).length).sum).sum

/-- A concrete combinatorial interpretation for Problem 6.4 on `Qτ`. The
evaluations at all natural dilations determine the magic coefficients uniquely. -/
def wishpool_target_prop : Prop :=
  ∀ (n : Nat) (τ : Fin n → Fin n → Prop), (∀ x, τ x x) →
    (∀ x y z, τ x y → τ y z → τ x z) →
    ∀ t : Nat,
      ((List.range n).map fun j => j + 1).prod * thawinrakEhrhartCount τ t =
        ((List.finRange (n + 1)).map fun i =>
          thawinrakObjectCount τ i.val * t ^ i.val * (1 + t) ^ (n - i.val)).sum
