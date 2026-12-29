import CStarAbsorption.CharacterTensorGram

/-! # Scalar row-column control of represented character tensors -/
namespace CStarAbsorption

open MeasureTheory MulOpposite
open scoped TensorProduct

theorem nonnegative_le_norm_sq_of_sqrt_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : Real.sqrt a ≤ b) : a ≤ b^2 := by
  have hs := Real.sq_sqrt ha
  nlinarith [Real.sqrt_nonneg a]

theorem characterColumnGram_norm_le {I : Type*} (s : Finset I)
    (a b : I → C(UnitAddCircle, ℂ)) :
    ‖characterColumnGram s a b‖ ≤ ‖scalarColumnL2 (separatedCircleKernel s a b)‖^2 := by
  apply (ContinuousMap.norm_le _ (sq_nonneg _)).mpr
  intro y
  rw [characterColumnGram_integral]
  have h := norm_integral_le_integral_norm (μ := (volume : Measure UnitAddCircle))
    (fun x => star (separatedCircleKernel s a b (x,y))*separatedCircleKernel s a b (x,y))
  simp only [norm_mul, norm_star, ← pow_two] at h
  apply h.trans
  apply nonnegative_le_norm_sq_of_sqrt_le
  · exact integral_nonneg (fun x => sq_nonneg _)
  · exact norm_nonneg _
  · have hb := (scalarColumnL2 (separatedCircleKernel s a b)).norm_coe_le_norm y
    change ‖Real.sqrt (∫ x, ‖separatedCircleKernel s a b (x,y)‖^2)‖ ≤ _ at hb
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using hb

theorem characterRowGram_norm_le {I : Type*} (s : Finset I)
    (a b : I → C(UnitAddCircle, ℂ)) :
    ‖characterRowGram s a b‖ ≤ ‖scalarRowL2 (separatedCircleKernel s a b)‖^2 := by
  apply (ContinuousMap.norm_le _ (sq_nonneg _)).mpr
  intro x
  rw [characterRowGram_integral]
  have h := norm_integral_le_integral_norm (μ := (volume : Measure UnitAddCircle))
    (fun y => separatedCircleKernel s a b (x,y)*star (separatedCircleKernel s a b (x,y)))
  simp only [norm_mul, norm_star, ← pow_two] at h
  apply h.trans
  apply nonnegative_le_norm_sq_of_sqrt_le
  · exact integral_nonneg (fun y => sq_nonneg _)
  · exact norm_nonneg _
  · have hb := (scalarRowL2 (separatedCircleKernel s a b)).norm_coe_le_norm x
    change ‖Real.sqrt (∫ y, ‖separatedCircleKernel s a b (x,y)‖^2)‖ ≤ _ at hb
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using hb

theorem character_tensor_rowColumn_le_scalar {G I : Type*} [Group G] [DecidableEq G]
    (g : G) (hg : orderOf g = 0) (s : Finset I) (a b : I → C(UnitAddCircle, ℂ))
    (ha : ∀ i ∈ s, a i ∈ (fourierSubalgebra (T := 1)))
    (hb : ∀ i ∈ s, b i ∈ (fourierSubalgebra (T := 1))) :
    rowColumnSize G (∑ i ∈ s, groupCircleCalculus g (a i) ⊗ₜ[ℂ]
      op (groupCircleCalculus g (b i))) ≤ scalarRowColumnSize (separatedCircleKernel s a b) := by
  have hc := Real.sqrt_le_sqrt (characterColumnGram_norm_le s a b)
  have hr := Real.sqrt_le_sqrt (characterRowGram_norm_le s a b)
  rw [Real.sqrt_sq (norm_nonneg _)] at hc hr
  have h := character_tensor_rowColumn_le_grams g hg s a b ha hb
  unfold scalarRowColumnSize
  linarith

theorem separatedCircleKernel_characters (s : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℂ) :
    separatedCircleKernel s (fun n => c n • fourier n.1) (fun n => fourier n.2) =
      ∑ n ∈ s, c n • torusCharacter n := by
  ext z
  rcases z with ⟨x,y⟩
  rw [separatedCircleKernel_apply]
  simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, torusCharacter_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro n hn
  ring

theorem character_coefficient_tensor_bound {G : Type*} [Group G] [DecidableEq G]
    (g : G) (hg : orderOf g = 0) (s : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℂ) :
    rowColumnSize G (∑ n ∈ s, c n •
      (regularElement (g^n.1) ⊗ₜ[ℂ] op (regularElement (g^n.2)))) ≤
      scalarRowColumnSize (∑ n ∈ s, c n • torusCharacter n) := by
  have h := character_tensor_rowColumn_le_scalar g hg s
    (fun n => c n • fourier n.1) (fun n => fourier n.2)
    (fun n _ => (fourierSubalgebra (T := 1)).smul_mem
      (Algebra.subset_adjoin ⟨n.1,rfl⟩) (c n))
    (fun n _ => Algebra.subset_adjoin ⟨n.2,rfl⟩)
  rw [separatedCircleKernel_characters] at h
  simpa only [map_smul, groupCircleCalculus_character, TensorProduct.smul_tmul'] using h

end CStarAbsorption
