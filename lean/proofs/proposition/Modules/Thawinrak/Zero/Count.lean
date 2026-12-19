import Thawinrak.Zero.Corr

/-
Bridge for the Lean4Human preorder-polytope target of Thawinrak Problem 6.4, written for this
submission. For a fixed owner and distinguished labels, the Foata-type map from words to
permutations is injective, and right multiplication by one fixed word injects the permutations
back into the words, so every admissible permutation comes from a word. Hence the target's
objects of each statistic are counted by the frozen objects with zero weights.
-/

namespace L4HZero

open Finset Equiv Equiv.Perm L4HBridge

variable {n : ℕ}

theorem distW_mul {sz : Fin n → ℕ} (π w : Perm (Fin n)) (x : Fin n) :
    distW sz (π * w) x = (distW sz w x).map π := by
  unfold distW
  split_ifs <;> rfl

theorem ownW_mul {sz : Fin n → ℕ} (π w : Perm (Fin n)) (l : Fin n) :
    ownW sz (π * w) l = ownW sz w (π⁻¹ l) := by
  unfold ownW
  rw [mul_inv_rev, Perm.mul_apply]

theorem shift_word {o : Own n} {d : Fin n → Option (Fin n)} {w0 π : Perm (Fin n)}
    (hF0 : FirstOK (fun x => pSize o x) w0) (ho0 : ownW (fun x => pSize o x) w0 = o)
    (hd0 : distW (fun x => pSize o x) w0 = d) (hπ : PermOK o d π) :
    FirstOK (fun x => pSize o x) (π * w0) ∧ ownW (fun x => pSize o x) (π * w0) = o ∧
      distW (fun x => pSize o x) (π * w0) = d := by
  refine ⟨?_, ?_, ?_⟩
  · intro x j hj1 hj2
    obtain ⟨first, hf1, hf2⟩ := hF0 x j hj1 hj2
    refine ⟨first, hf1, ?_⟩
    have hjb : InBlk (fun x => pSize o x) x j := ⟨hj1, hj2⟩
    have hfb : InBlk (fun x => pSize o x) x first := by
      unfold InBlk at hjb ⊢
      omega
    have hleast : IsLeastL o x (w0 first) := by
      rw [← ho0]
      exact (isLeastL_ownW hF0).2 ⟨by rwa [pinv_app], by rw [pinv_app]; exact hf1⟩
    have hfix : π (w0 first) = w0 first := (hπ _).2 ⟨x, Or.inl hleast⟩
    show π (w0 first) ≤ π (w0 j)
    rw [hfix]
    apply hleast.2
    rw [(hπ _).1, ← ho0, ownW_eq_inl, pinv_app]
    exact hjb
  · funext l
    rw [ownW_mul, ho0]
    have := (hπ (π⁻¹ l)).1
    rw [papp_inv] at this
    exact this.symm
  · funext x
    rw [distW_mul, hd0]
    rcases hdx : d x with _ | l
    · rfl
    · show some (π l) = some l
      rw [(hπ l).2 ⟨x, Or.inr hdx⟩]

theorem exists_word {o : Own n} {d : Fin n → Option (Fin n)} {π : Perm (Fin n)}
    (hno : ∀ l J, o l ≠ some (Sum.inr J)) (hD : DistOK o d) (hP : PermOK o d π) :
    ∃ w : Perm (Fin n), FirstOK (fun x => pSize o x) w ∧ ownW (fun x => pSize o x) w = o ∧
      distW (fun x => pSize o x) w = d ∧
        foata (loR (fun x => pSize o x)) (hiR (fun x => pSize o x)) w = π := by
  classical
  have hS : SzOK (fun x => pSize o x) := szOK_of hno hD
  have hR := regOK hS.le
  obtain ⟨w0, hw0⟩ := exists_base hno hD
  obtain ⟨hF0, ho0, hd0⟩ := base_props hno hD hw0
  have hmaps : Set.MapsTo (foata (loR (fun x => pSize o x)) (hiR (fun x => pSize o x)))
      (univ.filter fun w : Perm (Fin n) => FirstOK (fun x => pSize o x) w ∧
        ownW (fun x => pSize o x) w = o ∧ distW (fun x => pSize o x) w = d)
      (univ.filter fun π : Perm (Fin n) => PermOK o d π) := by
    intro w hw
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hw ⊢
    obtain ⟨hF, ho, hd⟩ := hw
    have h := permOK_word hS hF
    rwa [ho, hd] at h
  have hinj : Set.InjOn (foata (loR (fun x => pSize o x)) (hiR (fun x => pSize o x)))
      (univ.filter fun w : Perm (Fin n) => FirstOK (fun x => pSize o x) w ∧
        ownW (fun x => pSize o x) w = o ∧ distW (fun x => pSize o x) w = d) := by
    intro w1 hw1 w2 hw2 he
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hw1 hw2
    exact foata_inj hR (lo_det hS hw1.1 hw2.1 (hw1.2.1.trans hw2.2.1.symm)
      (hw1.2.2.trans hw2.2.2.symm)) he
  have hle : (univ.filter fun π : Perm (Fin n) => PermOK o d π).card ≤
      (univ.filter fun w : Perm (Fin n) => FirstOK (fun x => pSize o x) w ∧
        ownW (fun x => pSize o x) w = o ∧ distW (fun x => pSize o x) w = d).card := by
    refine card_le_card_of_injOn (fun π => π * w0) ?_ ?_
    · intro π hπ
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hπ ⊢
      exact shift_word hF0 ho0 hd0 hπ
    · intro π1 _ π2 _ he
      exact mul_right_cancel he
  have hsurj := surjOn_of_injOn_of_card_le _ hmaps hinj hle
  have hπ : π ∈ ((univ.filter fun π : Perm (Fin n) => PermOK o d π : Finset _) :
      Set (Perm (Fin n))) := by
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
    exact hP
  obtain ⟨w, hw, hwπ⟩ := hsurj hπ
  simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hw
  exact ⟨w, hw.1, hw.2.1, hw.2.2, hwπ⟩

end L4HZero
