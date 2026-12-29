import CStarAbsorption.BlockNormalization

/-! # P01: complete cancellation followed by a nonzero boundary merge -/

namespace FreeComplements
open CStarAbsorption
variable {I : Type*}

theorem powerRun_cancel_boundary (l r : List (I × ℤ)) (a : I) (z : ℤ) :
    powerRunEval (l ++ [(a, z)]) * powerRunEval ((a, -z) :: r) =
      powerRunEval (l ++ r) := by
  simp [powerRunEval, zpow_neg, mul_assoc]

theorem powerRun_cancel_merge_boundary (l r : List (I × ℤ)) (a h : I) (u v z : ℤ) :
    powerRunEval (l ++ [(h, u), (a, -z)]) * powerRunEval ((a, z) :: (h, v) :: r) =
      powerRunEval (l ++ (h, u + v) :: r) := by
  have hc := powerRun_cancel_boundary (l ++ [(h, u)]) ((h, v) :: r) a (-z)
  simp only [neg_neg, List.append_assoc, List.singleton_append] at hc
  rw [hc, powerRunEval_merge]

theorem powerRun_cancel_merge_normal_form (l r : List (I × ℤ)) (a h : I) (u v z : ℤ)
    (hl : (l ++ [(h, u)]).IsChain (fun x y => x.1 ≠ y.1))
    (hr : ((h, v) :: r).IsChain (fun x y => x.1 ≠ y.1))
    (hnl : ∀ x ∈ l, x.2 ≠ 0) (hnr : ∀ x ∈ r, x.2 ≠ 0) (huv : u + v ≠ 0) :
    ∃ w : List (I × ℤ), w.IsChain (fun x y => x.1 ≠ y.1) ∧
      (∀ x ∈ w, x.2 ≠ 0) ∧
      powerRunEval w = powerRunEval (l ++ [(h, u), (a, -z)]) *
        powerRunEval ((a, z) :: (h, v) :: r) ∧
      w.length = l.length + r.length + 1 ∧ powerRunEval w ≠ 1 := by
  refine ⟨l ++ (h, u + v) :: r, powerRun_merge_chain l r h u v hl hr, ?_,
    (powerRun_cancel_merge_boundary l r a h u v z).symm, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hnl x hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact huv
      · exact hnr x hx
  · simp only [List.length_append, List.length_cons]
    omega
  · rw [← powerRunEval_merge l r h u v]
    exact powerRun_merge_ne_one l r h u v hl hr hnl hnr huv
end FreeComplements
