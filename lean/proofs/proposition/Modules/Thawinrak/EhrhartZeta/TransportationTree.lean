import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Order.PiLex
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Thawinrak.EhrhartZeta.MatrixEhrhartZeta

/-
Adapted from TrureTuring, the-omega-institute/trureturing at commit
696f29eed956d53552c75b5eaf38af31f3bad616, file D5/S3/Combinatorics/Poset/EhrhartZeta/TransportationTree.lean,
licensed under the Apache License, Version 2.0. Formalizes results of Warut Thawinrak,
Preorder-Filter Polytopes (arXiv:2612.13314v1). Changes: module renamed to Thawinrak.EhrhartZeta.TransportationTree,
dependency lines replaced by the previous module of a linear chain, the source header,
option-setting lines removed, the file split into two modules at minimum_isTree, and the
private marker removed from step, step_ne_zero_iff, step_bounds and balance_step so that the
second module can use them.
-/


open scoped BigOperators Classical

namespace MatrixTransportation

variable {L R : Type*} {r : L → R → Prop}

/-- An indexed edge is an allowed ordered pair, from the left side to the right side. -/
abbrev Edge (r : L → R → Prop) := {p : L × R // r p.1 p.2}

noncomputable instance [Fintype L] [Fintype R] : Fintype (Edge r) :=
  Fintype.ofFinite _

abbrev Flow (r : L → R → Prop) := Edge r → ℤ

def Edge.left (e : Edge r) : L ⊕ R := .inl e.val.1

def Edge.right (e : Edge r) : L ⊕ R := .inr e.val.2

def Edge.key (e : Edge r) : Sym2 (L ⊕ R) := s(e.left, e.right)

theorem Edge.key_injective : Function.Injective (Edge.key (r := r)) := by
  intro e d h
  rcases Sym2.eq_iff.mp h with h | h
  · exact Subtype.ext (Prod.ext (Sum.inl.inj h.1) (Sum.inr.inj h.2))
  · exact (Sum.inl_ne_inr h.1).elim

/-- The graph of a subset of the allowed edges, on the full vertex type. -/
def graph (P : Edge r → Prop) : SimpleGraph (L ⊕ R) where
  Adj
    | .inl u, .inr v => ∃ h : r u v, P ⟨(u, v), h⟩
    | .inr v, .inl u => ∃ h : r u v, P ⟨(u, v), h⟩
    | _, _ => False
  symm := ⟨by intro a b; cases a <;> cases b <;> simp_all⟩
  loopless := ⟨by intro a; cases a <;> exact not_false⟩

@[simp] theorem graph_adj_edge (P : Edge r → Prop) (e : Edge r) :
    (graph P).Adj e.left e.right ↔ P e := by
  rcases e with ⟨⟨u, v⟩, h⟩
  change (∃ hr : r u v, P ⟨(u, v), hr⟩) ↔ P ⟨(u, v), h⟩
  exact ⟨fun ⟨_, hP⟩ => hP, fun hP => ⟨h, hP⟩⟩

theorem graph_mono {P Q : Edge r → Prop} (h : ∀ e, P e → Q e) :
    graph P ≤ graph Q := by
  rintro (u | v) (u' | v') hAdj
  · exact False.elim hAdj
  · obtain ⟨hr, hP⟩ := hAdj
    exact ⟨hr, h _ hP⟩
  · obtain ⟨hr, hP⟩ := hAdj
    exact ⟨hr, h _ hP⟩
  · exact False.elim hAdj

def support (f : Flow r) : SimpleGraph (L ⊕ R) := graph fun e => 0 < f e

@[simp] theorem support_adj_edge (f : Flow r) (e : Edge r) :
    (support f).Adj e.left e.right ↔ 0 < f e :=
  graph_adj_edge _ _

noncomputable def indicator (a b : L ⊕ R) : ℤ := if a = b then 1 else 0

noncomputable def incidence (a : L ⊕ R) (e : Edge r) : ℤ :=
  indicator a e.left - indicator a e.right

variable [Fintype L] [Fintype R]

/-- Signed margin, positive on the left and negative on the right. -/
noncomputable def balance (f : Flow r) (a : L ⊕ R) : ℤ :=
  ∑ e, incidence a e * f e

noncomputable def row (f : Flow r) (u : L) : ℤ := balance f (.inl u)

noncomputable def col (f : Flow r) (v : R) : ℤ := -balance f (.inr v)

theorem row_eq_sum (f : Flow r) (u : L) :
    row f u = ∑ e, if u = e.val.1 then f e else 0 := by
  unfold row balance
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : u = e.val.1 <;> simp [incidence, indicator, Edge.left, Edge.right, h]

theorem col_eq_sum (f : Flow r) (v : R) :
    col f v = ∑ e, if v = e.val.2 then f e else 0 := by
  unfold col balance
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : v = e.val.2 <;> simp [incidence, indicator, Edge.left, Edge.right, h]

def Feasible (a : L → ℤ) (b : R → ℤ) (f : Flow r) : Prop :=
  (∀ e, 0 ≤ f e) ∧ (∀ u, row f u = a u) ∧ (∀ v, col f v = b v)

abbrev LexLT [LinearOrder (Edge r)] (f g : Flow r) : Prop := toLex f < toLex g

def IsMinimum [LinearOrder (Edge r)] (a : L → ℤ) (b : R → ℤ) (f : Flow r) : Prop :=
  Feasible a b f ∧ ∀ g, Feasible a b g → ¬ LexLT g f

theorem IsMinimum.unique [LinearOrder (Edge r)] {a : L → ℤ} {b : R → ℤ} {f g : Flow r}
    (hf : IsMinimum a b f) (hg : IsMinimum a b g) : f = g :=
  toLex.injective (le_antisymm (le_of_not_gt (hf.2 g hg.1)) (le_of_not_gt (hg.2 f hf.1)))

theorem balance_add (f g : Flow r) (a : L ⊕ R) :
    balance (f + g) a = balance f a + balance g a := by
  simp [balance, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem balance_smul (k : ℤ) (f : Flow r) (a : L ⊕ R) :
    balance (k • f) a = k * balance f a := by
  simp [balance, Finset.mul_sum, mul_left_comm]

theorem balance_sub (f g : Flow r) (a : L ⊕ R) :
    balance (f - g) a = balance f a - balance g a := by
  simp [balance, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem exists_minimum [LinearOrder (Edge r)] {a : L → ℤ} {b : R → ℤ}
    (h : ∃ f, Feasible (r := r) a b f) : ∃ f, IsMinimum (r := r) a b f := by
  have bound (f : Flow r) (hf : Feasible a b f) (e : Edge r) :
      f e ≤ a e.val.1 := by
    rw [← hf.2.1 e.val.1, row_eq_sum]
    simpa using (Finset.single_le_sum
      (f := fun d : Edge r => if e.val.1 = d.val.1 then f d else 0)
      (fun d _ => by split <;> simp [hf.1])
      (Finset.mem_univ e))
  let boxes := Fintype.piFinset fun e : Edge r => Finset.Icc 0 (a e.val.1)
  let flows := (boxes.filter (Feasible a b)).map
    (show (Flow r) ↪ Lex (Flow r) from toLex.toEmbedding)
  have mem (f : Flow r) : toLex f ∈ flows ↔ Feasible a b f := by
    constructor
    · intro hf
      obtain ⟨g, hg, hgf⟩ := Finset.mem_map.mp hf
      have : g = f := toLex.injective hgf
      exact this ▸ (Finset.mem_filter.mp hg).2
    · intro hf
      refine Finset.mem_map.mpr ⟨f, Finset.mem_filter.mpr ⟨?_, hf⟩, rfl⟩
      exact Fintype.mem_piFinset.mpr fun e => Finset.mem_Icc.mpr ⟨hf.1 e, bound f hf e⟩
  obtain ⟨f₀, hf₀⟩ := h
  have hne : flows.Nonempty := ⟨toLex f₀, (mem f₀).mpr hf₀⟩
  refine ⟨ofLex (flows.min' hne), (mem _).mp (Finset.min'_mem _ hne), ?_⟩
  intro g hg hlt
  exact not_lt_of_ge (Finset.min'_le _ _ ((mem g).mpr hg)) hlt

/-- The unit signed flow on a single oriented step of a walk. -/
noncomputable def step (a b : L ⊕ R) (e : Edge r) : ℤ :=
  if a = e.left ∧ b = e.right then 1
  else if a = e.right ∧ b = e.left then -1
  else 0

omit [Fintype L] [Fintype R] in
theorem step_ne_zero_iff (a b : L ⊕ R) (e : Edge r) :
    step a b e ≠ 0 ↔ e.key = s(a, b) := by
  rw [Edge.key, Sym2.eq_iff]
  have aux : (e.left = a ∧ e.right = b ∨ e.left = b ∧ e.right = a) ↔
      (a = e.left ∧ b = e.right ∨ a = e.right ∧ b = e.left) := by
    constructor <;> rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact Or.inl ⟨h₁.symm, h₂.symm⟩
    · exact Or.inr ⟨h₂.symm, h₁.symm⟩
    · exact Or.inl ⟨h₁.symm, h₂.symm⟩
    · exact Or.inr ⟨h₂.symm, h₁.symm⟩
  rw [aux]
  by_cases h : a = e.left ∧ b = e.right
  · simp [step, h]
  · by_cases h' : a = e.right ∧ b = e.left
    · rw [step, ite_eq_right h, ite_eq_left h']
      exact iff_of_true (by decide) (Or.inr h')
    · rw [step, ite_eq_right h, ite_eq_right h']
      exact iff_of_false (not_not_intro rfl) (not_or.mpr ⟨h, h'⟩)

omit [Fintype L] [Fintype R] in
theorem step_bounds (a b : L ⊕ R) (e : Edge r) :
    -1 ≤ step a b e ∧ step a b e ≤ 1 := by
  unfold step
  split
  · decide
  · split <;> decide

theorem balance_step {a b : L ⊕ R} (h : (graph fun _ : Edge r => True).Adj a b)
    (v : L ⊕ R) : balance (step (r := r) a b) v = indicator v a - indicator v b := by
  have oneTerm (e : Edge r) (he : e.key = s(a, b)) :
      balance (step (r := r) a b) v = incidence v e * step a b e := by
    unfold balance
    refine Finset.sum_eq_single e (fun d _ hd => ?_) (by simp)
    have hz : step a b d = 0 := by
      by_contra hne
      exact hd (Edge.key_injective (((step_ne_zero_iff _ _ _).mp hne).trans he.symm))
    simp [hz]
  rcases a with u | v'
  · rcases b with u' | v'
    · exact False.elim h
    · obtain ⟨hr, _⟩ := h
      rw [oneTerm ⟨(u, v'), hr⟩ rfl]
      simp [incidence, step, Edge.left, Edge.right]
  · rcases b with u | w
    · obtain ⟨hr, _⟩ := h
      rw [oneTerm ⟨(u, v'), hr⟩ (by simp [Edge.key, Edge.left, Edge.right, Sym2.eq_swap])]
      simp [incidence, step, Edge.left, Edge.right, neg_sub]
    · exact False.elim h

/-- The signed edge vector of a walk. Left-to-right traversal contributes one. -/
noncomputable def walkFlow {G : SimpleGraph (L ⊕ R)} {a b : L ⊕ R} :
    G.Walk a b → Flow r
  | .nil => 0
  | @SimpleGraph.Walk.cons _ _ u v _ _ p => step u v + walkFlow p

theorem balance_walkFlow {G : SimpleGraph (L ⊕ R)}
    (hG : G ≤ graph fun _ : Edge r => True) {a b : L ⊕ R} (p : G.Walk a b)
    (v : L ⊕ R) : balance (walkFlow (r := r) p) v = indicator v a - indicator v b := by
  induction p with
  | nil => simp [walkFlow, balance]
  | cons h p ih =>
    rw [walkFlow, balance_add, balance_step (hG h), ih]
    omega

omit [Fintype L] [Fintype R] in
theorem walkFlow_eq_zero_of_notMem {G : SimpleGraph (L ⊕ R)} {a b : L ⊕ R}
    (p : G.Walk a b) (e : Edge r) (he : e.key ∉ p.edges) : walkFlow p e = 0 := by
  induction p with
  | nil => rfl
  | @cons u v w h p ih =>
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at he
    simp [walkFlow, ih he.2, not_not.mp ((step_ne_zero_iff u v e).not.mpr he.1)]

omit [Fintype L] [Fintype R] in
theorem walkFlow_bounds {G : SimpleGraph (L ⊕ R)} {a b : L ⊕ R}
    (p : G.Walk a b) (hp : p.IsTrail) (e : Edge r) :
    -1 ≤ walkFlow p e ∧ walkFlow p e ≤ 1 := by
  induction p with
  | nil => change -1 ≤ (0 : ℤ) ∧ 0 ≤ (1 : ℤ); decide
  | @cons u v w h p ih =>
    have hnd := List.nodup_cons.mp hp.edges_nodup
    by_cases he : e.key = s(u, v)
    · have hz := walkFlow_eq_zero_of_notMem p e (he ▸ hnd.1)
      simpa [walkFlow, hz] using step_bounds u v e
    · have hz := not_not.mp ((step_ne_zero_iff u v e).not.mpr he)
      simpa [walkFlow, hz] using ih ⟨hnd.2⟩

omit [Fintype L] [Fintype R] in
theorem walkFlow_ne_zero_of_mem {G : SimpleGraph (L ⊕ R)} {a b : L ⊕ R}
    (p : G.Walk a b) (hp : p.IsTrail) (e : Edge r) (he : e.key ∈ p.edges) :
    walkFlow p e ≠ 0 := by
  induction p with
  | nil => simp at he
  | @cons u v w h p ih =>
    have hnd := List.nodup_cons.mp hp.edges_nodup
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with he | he
    · have hz := walkFlow_eq_zero_of_notMem p e (he ▸ hnd.1)
      simpa [walkFlow, hz] using (step_ne_zero_iff u v e).mpr he
    · have hne : e.key ≠ s(u, v) := fun hEq => hnd.1 (show s(u, v) ∈ p.edges by rwa [← hEq])
      have hz := not_not.mp ((step_ne_zero_iff u v e).not.mpr hne)
      simpa [walkFlow, hz] using ih ⟨hnd.2⟩ he

omit [Fintype L] [Fintype R] in
theorem exists_edge_of_mem_edgeSet {P : Edge r → Prop} {s : Sym2 (L ⊕ R)}
    (hs : s ∈ (graph P).edgeSet) : ∃ e, e.key = s ∧ P e := by
  induction s using Sym2.ind with
  | h a b =>
    have hab := (SimpleGraph.mem_edgeSet _).mp hs
    rcases a with u | v
    · rcases b with u' | v
      · exact False.elim hab
      · obtain ⟨hr, hP⟩ := hab
        exact ⟨⟨(u, v), hr⟩, rfl, hP⟩
    · rcases b with u | w
      · obtain ⟨hr, hP⟩ := hab
        exact ⟨⟨(u, v), hr⟩, Sym2.eq_swap, hP⟩
      · exact False.elim hab

theorem minimum_acyclic [LinearOrder (Edge r)] {a : L → ℤ} {b : R → ℤ} {f : Flow r}
    (hf : IsMinimum a b f) : (support f).IsAcyclic := by
  intro v p hp
  let δ : Flow r := walkFlow p
  have hδ (e : Edge r) : -1 ≤ δ e ∧ δ e ≤ 1 :=
    walkFlow_bounds p hp.isCircuit.isTrail e
  have hzero (e : Edge r) (he : δ e ≠ 0) : 0 < f e := by
    have hm : e.key ∈ p.edges := by
      by_contra hnot
      exact he (walkFlow_eq_zero_of_notMem p e hnot)
    exact (support_adj_edge f e).mp ((SimpleGraph.mem_edgeSet _).mp (p.edges_subset_edgeSet hm))
  have hnz : {e | δ e ≠ 0}.Nonempty := by
    obtain ⟨s, hs⟩ := p.edges.exists_mem_of_ne_nil (by simp [hp.not_nil])
    obtain ⟨e, he, _⟩ := exists_edge_of_mem_edgeSet (p.edges_subset_edgeSet hs)
    exact ⟨e, walkFlow_ne_zero_of_mem p hp.isCircuit.isTrail e (he.symm ▸ hs)⟩
  obtain ⟨e, he : δ e ≠ 0, hfirst⟩ := (wellFounded_lt (α := Edge r)).has_min _ hnz
  let k : ℤ := if δ e < 0 then 1 else -1
  let g : Flow r := f + k • δ
  have hbetter : LexLT g f := by
    refine ⟨e, fun d hd => ?_, ?_⟩
    · have hz : δ d = 0 := by
        by_contra hd'
        exact hfirst d hd' hd
      simp [g, hz]
    · change f e + k * δ e < f e
      unfold k
      split <;> simp <;> omega
  have hbalance (u : L ⊕ R) : balance g u = balance f u := by
    have h : balance δ u = 0 := by
      simpa only [sub_self] using
        balance_walkFlow (r := r) (G := support f) (graph_mono fun _ _ => trivial) p u
    change balance (f + k • δ) u = balance f u
    rw [balance_add, balance_smul, h, mul_zero, add_zero]
  refine hf.2 g ⟨fun d => ?_, fun u => ?_, fun w => ?_⟩ hbetter
  · change 0 ≤ f d + k * δ d
    by_cases hd : δ d = 0
    · simpa [hd] using hf.1.1 d
    · have hpos := hzero d hd
      have hb := hδ d
      unfold k
      split <;> simp <;> omega
  · exact (hbalance (.inl u)).trans (hf.1.2.1 u)
  · exact (congrArg Neg.neg (hbalance (.inr w))).trans (hf.1.2.2 w)

/-- The excess of the row margins over the column margins across a bipartite cut. -/
theorem cut_balance (f : Flow r) (U : Finset L) (V : Finset R) :
    (∑ u ∈ U, row f u) - (∑ v ∈ V, col f v) =
      ∑ e, ((if e.val.1 ∈ U then 1 else 0) - (if e.val.2 ∈ V then 1 else 0)) * f e := by
  simp only [row_eq_sum, col_eq_sum, sub_mul, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := U), Finset.sum_comm (s := V)]
  congr 1
  · apply Finset.sum_congr rfl
    intro e _
    rw [Finset.sum_ite_eq']
    split <;> simp
  · apply Finset.sum_congr rfl
    intro e _
    rw [Finset.sum_ite_eq']
    split <;> simp

private theorem exists_pos_of_sum_pos {I : Type*} [Fintype I] {w : I → ℤ}
    (h : 0 < ∑ i, w i) : ∃ i, 0 < w i := by
  by_contra! hle
  exact (not_le_of_gt h) (Finset.sum_nonpos fun i _ => hle i)

private theorem left_reaches_right {f : Flow r} {u : L} (h : 0 < row f u) :
    ∃ v : R, (support f).Adj (.inl u) (.inr v) := by
  rw [row_eq_sum] at h
  obtain ⟨e, he⟩ := exists_pos_of_sum_pos h
  by_cases hu : u = e.val.1
  · have hp : 0 < f e := by simpa [hu] using he
    exact ⟨e.val.2, hu.symm ▸ (support_adj_edge f e).mpr hp⟩
  · simp [hu] at he

/-- Residue connectivity when every non-root row is a multiple of the scale.
The root row need only be positive. The scale may equal the number of columns. -/
theorem connected_of_perturbed {a : L → ℤ} {x : R → ℤ} {M : ℤ}
    {f : Flow r} (hf : Feasible a (fun v => M * x v + 1) f)
    (root : L) (hM : (Fintype.card R : ℤ) ≤ M)
    (ha : ∀ u, 0 < a u)
    (hdiv : ∀ u, u ≠ root → M ∣ a u) : (support f).Connected := by
  let G := support f
  let U := Finset.univ.filter fun u : L => ¬ G.Reachable (.inl root) (.inl u)
  let V := Finset.univ.filter fun v : R => ¬ G.Reachable (.inl root) (.inr v)
  have hU (u : L) : u ∈ U ↔ ¬ G.Reachable (.inl root) (.inl u) := by simp [U]
  have hV (v : R) : v ∈ V ↔ ¬ G.Reachable (.inl root) (.inr v) := by simp [V]
  obtain ⟨w, hw⟩ := left_reaches_right ((hf.2.1 root).symm ▸ ha root)
  have hwV : w ∉ V := fun hw' => (hV w).mp hw' hw.reachable
  have hcut : (∑ u ∈ U, row f u) = ∑ v ∈ V, col f v := by
    apply sub_eq_zero.mp
    rw [cut_balance]
    apply Finset.sum_eq_zero
    intro e _
    rcases (hf.1 e).eq_or_lt with hzero | hpos
    · simp [← hzero]
    · have he : G.Adj e.left e.right := (support_adj_edge f e).mpr hpos
      have hreach : G.Reachable (.inl root) e.left ↔ G.Reachable (.inl root) e.right :=
        ⟨fun h => h.trans he.reachable, fun h => h.trans he.symm.reachable⟩
      have hmem : e.val.1 ∈ U ↔ e.val.2 ∈ V :=
        (hU _).trans (hreach.not.trans (hV _).symm)
      rw [if_congr hmem rfl rfl, sub_self, zero_mul]
  have hrow : M ∣ ∑ u ∈ U, row f u := by
    apply Finset.dvd_sum
    intro u hu
    rw [hf.2.1]
    apply hdiv u
    intro heq
    subst u
    exact (hU root).mp hu SimpleGraph.Reachable.rfl
  have hcol : (∑ v ∈ V, col f v) = M * (∑ v ∈ V, x v) + V.card := by
    simp [hf.2.2, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hcut, hcol] at hrow
  have hcardDvd : M ∣ (V.card : ℤ) :=
    (Int.dvd_add_right (dvd_mul_right M _)).mp hrow
  have hcardLt : (V.card : ℤ) < M := by
    have hlt : V.card < Fintype.card R := by
      apply Finset.card_lt_card
      exact Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ _, fun h => hwV (h ▸ Finset.mem_univ w)⟩
    exact (Int.ofNat_lt.mpr hlt).trans_le hM
  have hVempty : ¬V.Nonempty := by
    intro hne
    have hposNat := Finset.card_pos.mpr hne
    have hpos : (0 : ℤ) < V.card := by omega
    exact (not_le_of_gt hcardLt) (Int.le_of_dvd hpos hcardDvd)
  have reachRight (v : R) : G.Reachable (.inl root) (.inr v) := by
    by_contra hn
    exact hVempty ⟨v, (hV v).mpr hn⟩
  have reachAll (v : L ⊕ R) : G.Reachable (.inl root) v := by
    rcases v with u | v
    · obtain ⟨v, hv⟩ := left_reaches_right ((hf.2.1 u).symm ▸ ha u)
      exact (reachRight v).trans hv.symm.reachable
    · exact reachRight v
  let : Nonempty (L ⊕ R) := ⟨.inl root⟩
  exact ⟨fun u v => (reachAll u).symm.trans (reachAll v)⟩

/-- Every lexicographic minimum for these integral margins has spanning-tree support. -/
theorem minimum_isTree [LinearOrder (Edge r)] {a : L → ℤ} {x : R → ℤ} {M : ℤ}
    {f : Flow r} (hf : IsMinimum a (fun v => M * x v + 1) f)
    (root : L) (hM : (Fintype.card R : ℤ) ≤ M)
    (ha : ∀ u, 0 < a u)
    (hdiv : ∀ u, u ≠ root → M ∣ a u) : (support f).IsTree :=
  ⟨connected_of_perturbed hf.1 root hM ha hdiv, minimum_acyclic hf⟩

end MatrixTransportation
