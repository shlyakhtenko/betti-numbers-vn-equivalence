import CStarAbsorption.GroupCircleCalculus
import CStarAbsorption.RowColumnOperators

/-! # Transport of finite character tensor Gram expressions -/
namespace CStarAbsorption

open MeasureTheory MulOpposite
open scoped TensorProduct

noncomputable def characterColumnGram {I : Type*} (s : Finset I)
    (a b : I → C(UnitAddCircle, ℂ)) : C(UnitAddCircle, ℂ) :=
  ∑ i ∈ s, ∑ j ∈ s, (∫ z : UnitAddCircle, star (a i z)*a j z) • (star (b i)*b j)

noncomputable def characterRowGram {I : Type*} (s : Finset I)
    (a b : I → C(UnitAddCircle, ℂ)) : C(UnitAddCircle, ℂ) :=
  ∑ i ∈ s, ∑ j ∈ s, (∫ z : UnitAddCircle, b i z*star (b j z)) • (a i*star (a j))

theorem groupCircleCalculus_columnGram {G I : Type*} [Group G] [DecidableEq G]
    (g : G) (hg : orderOf g = 0) (s : Finset I) (a b : I → C(UnitAddCircle, ℂ))
    (ha : ∀ i ∈ s, a i ∈ (fourierSubalgebra (T := 1))) :
    groupCircleCalculus g (characterColumnGram s a b) =
      ∑ i ∈ s, ∑ j ∈ s,
        canonicalTrace G (star (groupCircleCalculus g (a i))*groupCircleCalculus g (a j)) •
          (star (groupCircleCalculus g (b i))*groupCircleCalculus g (b j)) := by
  simp only [characterColumnGram, map_sum, map_smul, map_mul, map_star]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have h := groupCircleCalculus_polynomial_trace g hg (star (a i)*a j)
    ((fourierSubalgebra (T := 1)).mul_mem
      ((fourierSubalgebra (T := 1)).star_mem' (ha i hi)) (ha j hj))
  simp only [map_mul, map_star, ContinuousMap.mul_apply, ContinuousMap.star_apply] at h
  rw [h]

theorem groupCircleCalculus_rowGram {G I : Type*} [Group G] [DecidableEq G]
    (g : G) (hg : orderOf g = 0) (s : Finset I) (a b : I → C(UnitAddCircle, ℂ))
    (hb : ∀ i ∈ s, b i ∈ (fourierSubalgebra (T := 1))) :
    groupCircleCalculus g (characterRowGram s a b) =
      ∑ i ∈ s, ∑ j ∈ s,
        canonicalTrace G (groupCircleCalculus g (b i)*star (groupCircleCalculus g (b j))) •
          (groupCircleCalculus g (a i)*star (groupCircleCalculus g (a j))) := by
  simp only [characterRowGram, map_sum, map_smul, map_mul, map_star]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have h := groupCircleCalculus_polynomial_trace g hg (b i*star (b j))
    ((fourierSubalgebra (T := 1)).mul_mem (hb i hi)
      ((fourierSubalgebra (T := 1)).star_mem' (hb j hj)))
  simp only [map_mul, map_star, ContinuousMap.mul_apply, ContinuousMap.star_apply] at h
  rw [h]

theorem character_tensor_rowColumn_le_grams {G I : Type*} [Group G] [DecidableEq G]
    (g : G) (hg : orderOf g = 0) (s : Finset I) (a b : I → C(UnitAddCircle, ℂ))
    (ha : ∀ i ∈ s, a i ∈ (fourierSubalgebra (T := 1)))
    (hb : ∀ i ∈ s, b i ∈ (fourierSubalgebra (T := 1))) :
    rowColumnSize G (∑ i ∈ s, groupCircleCalculus g (a i) ⊗ₜ[ℂ]
      op (groupCircleCalculus g (b i))) ≤
        Real.sqrt ‖characterColumnGram s a b‖ + Real.sqrt ‖characterRowGram s a b‖ := by
  rw [rowColumnSize_sum, ← groupCircleCalculus_columnGram g hg s a b ha,
    ← groupCircleCalculus_rowGram g hg s a b hb]
  exact add_le_add (Real.sqrt_le_sqrt (groupCircleCalculus_norm_le g _))
    (Real.sqrt_le_sqrt (groupCircleCalculus_norm_le g _))

noncomputable def separatedCircleKernel {I : Type*} (s : Finset I)
    (a b : I → C(UnitAddCircle, ℂ)) : C(UnitAddCircle × UnitAddCircle, ℂ) :=
  ∑ i ∈ s, (a i).comp ⟨Prod.fst, continuous_fst⟩ * (b i).comp ⟨Prod.snd, continuous_snd⟩

theorem separatedCircleKernel_apply {I : Type*} (s : Finset I)
    (a b : I → C(UnitAddCircle, ℂ)) (x y : UnitAddCircle) :
    separatedCircleKernel s a b (x,y) = ∑ i ∈ s, a i x*b i y := by
  simp [separatedCircleKernel]

theorem characterColumnGram_integral {I : Type*} (s : Finset I)
    (a b : I → C(UnitAddCircle, ℂ)) (y : UnitAddCircle) :
    characterColumnGram s a b y =
      ∫ x, star (separatedCircleKernel s a b (x,y))*separatedCircleKernel s a b (x,y) := by
  simp only [characterColumnGram, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
    ContinuousMap.mul_apply, ContinuousMap.star_apply, smul_eq_mul]
  simp_rw [separatedCircleKernel_apply, star_sum, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro j hj
      rw [← integral_mul_const]
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [star_mul]
      ring
    · intro j hj
      apply continuous_circle_complex_integrable
      fun_prop
  · intro i hi
    apply continuous_circle_complex_integrable
    fun_prop

theorem characterRowGram_integral {I : Type*} (s : Finset I)
    (a b : I → C(UnitAddCircle, ℂ)) (x : UnitAddCircle) :
    characterRowGram s a b x =
      ∫ y, separatedCircleKernel s a b (x,y)*star (separatedCircleKernel s a b (x,y)) := by
  simp only [characterRowGram, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
    ContinuousMap.mul_apply, ContinuousMap.star_apply, smul_eq_mul]
  simp_rw [separatedCircleKernel_apply, star_sum, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro j hj
      rw [← integral_mul_const]
      apply integral_congr_ae
      filter_upwards [] with y
      simp only [star_mul]
      ring
    · intro j hj
      apply continuous_circle_complex_integrable
      fun_prop
  · intro i hi
    apply continuous_circle_complex_integrable
    fun_prop

end CStarAbsorption
