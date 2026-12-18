import Thawinrak.Zero.Count

/-
Bridge for the Lean4Human preorder-polytope target of Thawinrak Problem 6.4, written for this
submission. The target's decorated words of each statistic correspond one to one with the valid
frozen objects at zero weights of the same statistic.
-/

namespace L4HZero

open Finset Equiv Equiv.Perm L4HBridge

variable {n : ℕ}

/-- The frozen object read off a decorated word. -/
noncomputable def objOf (t : (Fin n → Fin (n + 1)) × (Fin n → Fin n) × (Fin n → Fin (n + 1))) :
    Obj n (univ.sum fun _ : Finset (Fin n) => (0 : ℕ)) :=
  (ownW (fun y => (t.1 y).val) (toPerm t.2.1), distW (fun y => (t.1 y).val) (toPerm t.2.1),
    foata (loR (fun y => (t.1 y).val)) (hiR (fun y => (t.1 y).val)) (toPerm t.2.1),
    fun l => t.2.2 ((toPerm t.2.1)⁻¹ l), fun _ => 0)

open Classical in
theorem count_eq (τ : Fin n → Fin n → Prop) (i : ℕ) :
    (univ.filter fun t : (Fin n → Fin (n + 1)) × (Fin n → Fin n) × (Fin n → Fin (n + 1)) =>
        thawinrakSizesAdmissible τ t.1 ∧ thawinrakDecoration t.1 t.2.1 t.2.2 ∧
          thawinrakStatistic t.1 t.2.2 = i).card =
      (univ.filter fun obj : Obj n (univ.sum fun _ : Finset (Fin n) => (0 : ℕ)) =>
        Valid τ (fun _ => 0) obj ∧ stat obj.1 obj.2.2.2.1 = i).card := by
  refine card_bij (fun t _ => objOf t) ?_ ?_ ?_
  · rintro ⟨s, f, m⟩ ht
    simp only [mem_filter, mem_univ, true_and] at ht ⊢
    obtain ⟨hA, hD, hSt⟩ := ht
    obtain ⟨hS, hH⟩ := (adm_iff τ s).1 hA
    have hw := toPerm_apply hD.1
    rw [← hw] at hD
    obtain ⟨hF, hM⟩ := (deco_iff s m (toPerm f)).1 hD
    refine ⟨(valid_word τ s hS hF m).2 ⟨hH, hM⟩, ?_⟩
    show stat (ownW (fun y => (s y).val) (toPerm f)) (fun l => m ((toPerm f)⁻¹ l)) = i
    rw [stat_word hS.le, ← statistic_eq, hSt]
  · rintro ⟨s1, f1, m1⟩ h1 ⟨s2, f2, m2⟩ h2 he
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    have ho := congrArg (fun x : Obj n _ => x.1) he
    have hd := congrArg (fun x : Obj n _ => x.2.1) he
    have hπ := congrArg (fun x : Obj n _ => x.2.2.1) he
    have hm := congrArg (fun x : Obj n _ => x.2.2.2.1) he
    simp only [objOf] at ho hd hπ hm
    obtain ⟨hS1, -⟩ := (adm_iff τ s1).1 h1.1
    obtain ⟨hS2, -⟩ := (adm_iff τ s2).1 h2.1
    have hs : s1 = s2 := by
      funext x
      apply Fin.ext
      have e1 := pSize_ownW (w := toPerm f1) hS1.le x
      have e2 := pSize_ownW (w := toPerm f2) hS2.le x
      rw [ho] at e1
      exact e1.symm.trans e2
    subst hs
    have hw1 := toPerm_apply h1.2.1.1
    have hw2 := toPerm_apply h2.2.1.1
    have hD1 := h1.2.1
    have hD2 := h2.2.1
    rw [← hw1] at hD1
    rw [← hw2] at hD2
    have hF1 := ((deco_iff s1 m1 _).1 hD1).1
    have hF2 := ((deco_iff s1 m2 _).1 hD2).1
    have hww : toPerm f1 = toPerm f2 := foata_inj (regOK hS1.le) (lo_det hS1 hF1 hF2 ho hd) hπ
    have hf : f1 = f2 := by rw [← hw1, ← hw2, hww]
    subst hf
    have hmm : m1 = m2 := by
      funext p
      have := congrFun hm (toPerm f1 p)
      simpa only [pinv_app] using this
    subst hmm
    rfl
  · rintro ⟨o, d, π, mk, c⟩ hobj
    simp only [mem_filter, mem_univ, true_and] at hobj
    obtain ⟨hV, hst⟩ := hobj
    obtain ⟨hH, -, hD, hP, hM⟩ : HallAd τ o ∧ (∀ J, ¬ IsFilterT τ J → bSize o (Sum.inr J) = 0) ∧
        DistOK o d ∧ PermOK o d π ∧ MarkOK (fun _ => 0) o d π mk c := hV
    have hno := no_inr hD hP hM
    have hc := colors_zero c
    subst hc
    obtain ⟨w, hF, ho, hd, hπ⟩ := exists_word hno hD hP
    have hS := szOK_of hno hD
    refine ⟨(fun x => ⟨pSize o x, Nat.lt_succ_of_le (pSize_le o x)⟩, ⇑w, fun p => mk (w p)),
      ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      refine ⟨(adm_iff τ _).2 ⟨hS, ?_⟩, (deco_iff _ _ w).2 ⟨hF, ?_⟩, ?_⟩
      · rw [← hallAd_word_iff τ hS.le w, ho]
        exact hH
      · have hM' : MarkOK (fun _ => 0) (ownW (fun x => pSize o x) w)
            (distW (fun x => pSize o x) w)
            (foata (loR (fun x => pSize o x)) (hiR (fun x => pSize o x)) w)
            (fun l => (fun p => mk (w p)) (w⁻¹ l))
            (fun _ => (0 : Fin ((univ.sum fun _ : Finset (Fin n) => (0 : ℕ)) + 1))) := by
          rw [ho, hd, hπ]
          simpa only [papp_inv] using hM
        exact (markOK_iff _ hS hF _).1 hM'
      · have e := stat_word hS.le w (fun p => mk (w p))
        rw [ho] at e
        simp only [papp_inv] at e
        rw [statistic_eq]
        rw [← hst]
        exact e.symm
    · show objOf (fun x => ⟨pSize o x, Nat.lt_succ_of_le (pSize_le o x)⟩, ⇑w, fun p => mk (w p)) =
        (o, d, π, mk, fun _ => 0)
      unfold objOf
      simp only [toPerm_coe]
      rw [ho, hd, hπ]
      simp only [papp_inv]

end L4HZero
