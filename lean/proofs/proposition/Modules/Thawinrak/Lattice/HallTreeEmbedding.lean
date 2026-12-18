import Thawinrak.Lattice.TransportationFeasibility

/-
Adapted from TrureTuring, the-omega-institute/trureturing at commit
696f29eed956d53552c75b5eaf38af31f3bad616, file D5/S3/Combinatorics/Geometry/Ehrhart/Thawinrak/Lattice/HallTreeEmbedding.lean,
licensed under the Apache License, Version 2.0. Formalizes results of Warut Thawinrak,
Preorder-Filter Polytopes (arXiv:2612.13314v1). Changes: module renamed to Thawinrak.Lattice.HallTreeEmbedding,
dependency lines replaced by the previous module of a linear chain, the source header
and option-setting lines removed.
-/

/-! The edge residues of a tree support determine the scaled flow and its demands. -/


open Finset MatrixEhrhartZeta MatrixTransportation

namespace ThawinrakSquarefree

variable {C R : Type*} [Fintype C] [Fintype R] {q : C → R → Prop}

theorem edge_le_scale {x : R → ℕ} {f : Flow (augmented q)}
    (hf : Feasible (fun _ => scale R) (columns (C := C) x) f)
    (e : Edge (augmented q)) : f e ≤ scale R := by
  classical
  have hr := hf.2.1 e.val.1
  rw [row_eq_sum] at hr
  change _ = scale R at hr
  rw [← hr]
  have h := single_le_sum (f := fun d : Edge (augmented q) =>
    if e.val.1 = d.val.1 then f d else 0)
    (fun d _ => by split <;> simp [hf.1 d]) (mem_univ e)
  convert h using 1
  · simp
  · apply Finset.sum_congr rfl
    intro d _
    by_cases hd : e.val.1 = d.val.1 <;> simp [hd]

/-- On a fixed acyclic support the edge residues modulo the scale, together with
the interval for positive edge values, recover the flow and the original demands. -/
theorem eq_of_same_forest {x y : R → ℕ} {f g : Flow (augmented q)}
    (hf : Feasible (fun _ => scale R) (columns (C := C) x) f)
    (hg : Feasible (fun _ => scale R) (columns (C := C) y) g)
    (hT : (support f).IsAcyclic) (hs : support f = support g) : f = g ∧ x = y := by
  have hpos (e : Edge (augmented q)) : 0 < f e ↔ 0 < g e := by
    rw [← support_adj_edge, hs, support_adj_edge]
  have hG : (graph (fun e => 0 < f e)).IsAcyclic := hT
  have hzero (e : Edge (augmented q)) (he : ¬ 0 < f e) : f e = 0 :=
    le_antisymm (not_lt.mp he) (hf.1 e)
  have hzero' (e : Edge (augmented q)) (he : ¬ 0 < f e) : g e = 0 :=
    le_antisymm (not_lt.mp ((hpos e).not.mp he)) (hg.1 e)
  have hrow (u : C ⊕ R) : scale R ∣ row f u - row g u := by
    simp [hf.2.1, hg.2.1]
  have hcol (v : Option R) : scale R ∣ col f v - col g v := by
    rw [hf.2.2, hg.2.2]
    cases v with
    | none =>
      refine ⟨(∑ j, (y j : ℤ)) - (∑ j, (x j : ℤ)), ?_⟩
      simp only [columns]
      ring
    | some j =>
      refine ⟨(x j : ℤ) - y j, ?_⟩
      simp only [columns]
      ring
  have hM : 0 < scale R := by unfold scale; omega
  have hfg : f = g := by
    funext e
    by_cases he : 0 < f e
    · have he' := (hpos e).mp he
      have hdiv := forest_flow_sub_dvd hG hzero hzero' hrow hcol e
      have hfM := edge_le_scale hf e
      have hgM := edge_le_scale hg e
      apply sub_eq_zero.mp
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv
      omega
    · rw [hzero e he, hzero' e he]
  refine ⟨hfg, funext fun j => ?_⟩
  have h := (hf.2.2 (some j)).symm.trans (hfg.symm ▸ hg.2.2 (some j))
  simp only [columns, sub_left_inj] at h
  have he := mul_left_cancel₀ hM.ne' h
  omega

end ThawinrakSquarefree
