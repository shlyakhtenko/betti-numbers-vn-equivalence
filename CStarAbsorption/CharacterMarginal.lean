import CStarAbsorption.CircleKernelEstimates

/-! # Character-polynomial marginals -/
namespace CStarAbsorption

open MeasureTheory

theorem continuous_circle_complex_integrable (f : UnitAddCircle → ℂ) (hf : Continuous f) :
    Integrable f := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem complex_kernel_row_integrable (p : C(UnitAddCircle × UnitAddCircle, ℂ))
    (x : UnitAddCircle) : Integrable (fun y => p (x,y)) :=
  continuous_circle_complex_integrable _
    (p.continuous.comp ((continuous_const (y := x)).prodMk continuous_id))

noncomputable def characterMarginal (p : C(UnitAddCircle × UnitAddCircle, ℂ)) :
    C(UnitAddCircle, ℂ) where
  toFun x := 2*(∫ y, p (x,y))
  continuous_toFun := by
    have h := continuous_parametric_integral_of_continuous
      (μ := (volume : Measure UnitAddCircle)) (f := fun x y => p (x,y)) p.continuous
      isCompact_univ
    simp only [Measure.restrict_univ] at h
    exact continuous_const.mul h

theorem characterMarginal_character (n : ℤ × ℤ) :
    characterMarginal (torusCharacter n) = (2*(∫ y : UnitAddCircle, fourier n.2 y)) • fourier n.1 := by
  ext x
  change 2*(∫ y, fourier n.1 x * fourier n.2 y) = _
  rw [integral_const_mul]
  simp only [ContinuousMap.smul_apply, smul_eq_mul]
  ring

theorem characterMarginal_zero : characterMarginal 0 = 0 := by
  ext x
  simp [characterMarginal]

theorem characterMarginal_add (p q : C(UnitAddCircle × UnitAddCircle, ℂ)) :
    characterMarginal (p+q) = characterMarginal p+characterMarginal q := by
  ext x
  simp only [characterMarginal, ContinuousMap.coe_mk, ContinuousMap.add_apply]
  rw [integral_add (complex_kernel_row_integrable p x) (complex_kernel_row_integrable q x)]
  ring

theorem characterMarginal_smul (a : ℂ) (p : C(UnitAddCircle × UnitAddCircle, ℂ)) :
    characterMarginal (a • p) = a • characterMarginal p := by
  ext x
  simp only [characterMarginal, ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul]
  rw [integral_const_mul]
  ring

theorem characterMarginal_mem {p : C(UnitAddCircle × UnitAddCircle, ℂ)}
    (hp : p ∈ torusCharacterAlgebra) : characterMarginal p ∈ (fourierSubalgebra (T := 1)) := by
  have hm : p ∈ torusCharacterAlgebra.toSubalgebra.toSubmodule := hp
  rw [torusCharacterAlgebra_span] at hm
  clear hp
  induction hm using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨n,rfl⟩ := hp
    rw [characterMarginal_character]
    exact (fourierSubalgebra (T := 1)).smul_mem (Algebra.subset_adjoin ⟨n.1,rfl⟩) _
  | zero => rw [characterMarginal_zero]; exact (fourierSubalgebra (T := 1)).zero_mem
  | add p q hp hq ihp ihq =>
    rw [characterMarginal_add]
    exact (fourierSubalgebra (T := 1)).add_mem ihp ihq
  | smul a p hp ih =>
    rw [characterMarginal_smul]
    exact (fourierSubalgebra (T := 1)).smul_mem ih a

theorem characterMarginal_re (p : C(UnitAddCircle × UnitAddCircle, ℂ)) (x : UnitAddCircle) :
    (characterMarginal p x).re = kernelMarginal volume (fun x y => torusRealPart p (x,y)) x := by
  have h := Complex.reCLM.integral_comp_comm (complex_kernel_row_integrable p x)
  change (∫ y, (p (x,y)).re) = (∫ y, p (x,y)).re at h
  simp only [characterMarginal, ContinuousMap.coe_mk, Complex.mul_re,
    Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, kernelMarginal, torusRealPart]
  rw [h]

theorem characterMarginal_real (p : C(UnitAddCircle × UnitAddCircle, ℂ))
    (hp : ∀ z, (p z).im = 0) (x : UnitAddCircle) : (characterMarginal p x).im = 0 := by
  have h := Complex.imCLM.integral_comp_comm (complex_kernel_row_integrable p x)
  change (∫ y, (p (x,y)).im) = (∫ y, p (x,y)).im at h
  simp only [hp, integral_zero] at h
  simp only [characterMarginal, ContinuousMap.coe_mk, Complex.mul_im,
    Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero, ← h, mul_zero]

theorem characterMarginal_finite (p : C(UnitAddCircle × UnitAddCircle, ℂ))
    (hp : p ∈ torusCharacterAlgebra) :
    ∃ c : ℤ →₀ ℂ, characterMarginal p = c.sum (fun n a => a • fourier n) := by
  have hm : characterMarginal p ∈ (fourierSubalgebra (T := 1)).toSubalgebra.toSubmodule :=
    characterMarginal_mem hp
  rw [fourierSubalgebra_coe] at hm
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hm
  exact ⟨c,hc.symm⟩

theorem characterMarginal_eq_real_marginal (p : C(UnitAddCircle × UnitAddCircle, ℂ))
    (hp : ∀ z, (p z).im = 0) (x : UnitAddCircle) :
    characterMarginal p x =
      (kernelMarginal volume (fun x y => torusRealPart p (x,y)) x : ℂ) := by
  apply Complex.ext
  · exact characterMarginal_re p x
  · exact characterMarginal_real p hp x

end CStarAbsorption
