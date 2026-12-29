import CStarAbsorption.KernelConjugateIdentity

/-! # Row-column size of continuous scalar kernels -/
namespace CStarAbsorption

open MeasureTheory

noncomputable def scalarRowL2 (H : C(UnitAddCircle × UnitAddCircle, ℂ)) :
    C(UnitAddCircle, ℝ) where
  toFun x := Real.sqrt (∫ y, ‖H (x,y)‖^2)
  continuous_toFun := by
    have h := continuous_parametric_integral_of_continuous
      (μ := (volume : Measure UnitAddCircle)) (f := fun x y => ‖H (x,y)‖^2)
      (H.continuous.norm.pow 2) isCompact_univ
    simp only [Measure.restrict_univ] at h
    exact Real.continuous_sqrt.comp h

noncomputable def scalarColumnL2 (H : C(UnitAddCircle × UnitAddCircle, ℂ)) :
    C(UnitAddCircle, ℝ) := scalarRowL2 (torusSwap H)

noncomputable def scalarRowColumnSize (H : C(UnitAddCircle × UnitAddCircle, ℂ)) : ℝ :=
  ‖scalarRowL2 H‖+‖scalarColumnL2 H‖

theorem scalarRowColumnSize_le (H : C(UnitAddCircle × UnitAddCircle, ℂ))
    (a : ℝ) (ha : 0 ≤ a)
    (hr : ∀ x, Real.sqrt (∫ y, ‖H (x,y)‖^2) ≤ a)
    (hc : ∀ x, Real.sqrt (∫ y, ‖H (y,x)‖^2) ≤ a) : scalarRowColumnSize H ≤ 2*a := by
  have hrow : ‖scalarRowL2 H‖ ≤ a := by
    apply (ContinuousMap.norm_le _ ha).mpr
    intro x
    change ‖Real.sqrt (∫ y, ‖H (x,y)‖^2)‖ ≤ a
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hr x
  have hcol : ‖scalarColumnL2 H‖ ≤ a := by
    apply (ContinuousMap.norm_le _ ha).mpr
    intro x
    change ‖Real.sqrt (∫ y, ‖H (y,x)‖^2)‖ ≤ a
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hc x
  exact add_le_add hrow hcol |>.trans (by ring_nf; rfl)

theorem character_residual_eq_real (q : C(UnitAddCircle × UnitAddCircle, ℂ))
    (hr : ∀ z, (q z).im = 0) (x y : UnitAddCircle) :
    (circleKernelDerivation q (characterMarginal q)-1) (x,y) =
      (circleKernelResidual (torusRealPart q) x y : ℂ) := by
  have hq : q (x,y) = ((q (x,y)).re : ℂ) := by
    apply Complex.ext
    · rfl
    · exact hr (x,y)
  change (characterMarginal q x-characterMarginal q y)*q (x,y)-1 = _
  rw [characterMarginal_eq_real_marginal q hr x, characterMarginal_eq_real_marginal q hr y, hq]
  simp only [circleKernelResidual, torusRealPart, ContinuousMap.coe_mk,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one]

theorem character_residual_norm_sq (q : C(UnitAddCircle × UnitAddCircle, ℂ))
    (hr : ∀ z, (q z).im = 0) (x y : UnitAddCircle) :
    ‖(circleKernelDerivation q (characterMarginal q)-1) (x,y)‖^2 =
      circleKernelResidual (torusRealPart q) x y ^ 2 := by
  rw [character_residual_eq_real q hr x y, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem exists_character_kernel_small_rowColumn (ε : ℝ) (hε : 0 < ε) :
    ∃ q ∈ torusCharacterAlgebra,
      (∀ z, (q z).im = 0) ∧ (∀ z, q z.swap = -q z) ∧
      scalarRowColumnSize (circleKernelDerivation q (characterMarginal q)-1) < ε := by
  obtain ⟨q,hq,hr,ha,he⟩ := exists_character_kernel_small_residual (ε/4) (by positivity)
  refine ⟨q,hq,hr,ha,?_⟩
  have h := scalarRowColumnSize_le (circleKernelDerivation q (characterMarginal q)-1)
    (ε/4) (by positivity)
    (fun x => by simpa only [character_residual_norm_sq q hr] using (he x).1.le)
    (fun x => by simpa only [character_residual_norm_sq q hr] using (he x).2.le)
  linarith

theorem scalarRowColumnSize_sup_formula (H : C(UnitAddCircle × UnitAddCircle, ℂ)) :
    scalarRowColumnSize H =
      (⨆ x : UnitAddCircle, Real.sqrt (∫ y, ‖H (x,y)‖^2)) +
      (⨆ y : UnitAddCircle, Real.sqrt (∫ x, ‖H (x,y)‖^2)) := by
  simp only [scalarRowColumnSize, ContinuousMap.norm_eq_iSup_norm,
    scalarRowL2, scalarColumnL2, torusSwap, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Prod.swap_prod_mk]

end CStarAbsorption
