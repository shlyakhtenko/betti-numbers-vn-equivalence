import CStarAbsorption.KernelPerturbation

/-! # Integrability and perturbation estimates for continuous circle kernels -/
namespace CStarAbsorption

open MeasureTheory

theorem unitCircle_volume_probability : IsProbabilityMeasure (volume : Measure UnitAddCircle) where
  measure_univ := UnitAddCircle.measure_univ

attribute [instance] unitCircle_volume_probability

theorem continuous_circle_integrable (f : UnitAddCircle → ℝ) (hf : Continuous f) :
    Integrable f := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem circle_kernel_row_continuous (q : C(UnitAddCircle × UnitAddCircle, ℝ))
    (x : UnitAddCircle) : Continuous (fun y => q (x,y)) :=
  q.continuous.comp ((continuous_const (y := x)).prodMk continuous_id)

theorem circle_kernel_marginal_continuous (q : C(UnitAddCircle × UnitAddCircle, ℝ)) :
    Continuous (kernelMarginal volume (fun x y => q (x,y))) := by
  have h := continuous_parametric_integral_of_continuous
    (μ := (volume : Measure UnitAddCircle)) (f := fun x y => q (x,y)) q.continuous
    isCompact_univ
  simp only [Measure.restrict_univ] at h
  exact continuous_const.mul h

theorem circle_kernel_marginal_error (q r : C(UnitAddCircle × UnitAddCircle, ℝ))
    (δ : ℝ) (he : ∀ x y, |r (x,y)-q (x,y)| ≤ δ) (x : UnitAddCircle) :
    |kernelMarginal volume (fun x y => r (x,y)) x -
      kernelMarginal volume (fun x y => q (x,y)) x| ≤ 2*δ :=
  kernelMarginal_sub_le volume _ _ δ
    (fun x => continuous_circle_integrable _ (circle_kernel_row_continuous q x))
    (fun x => continuous_circle_integrable _ (circle_kernel_row_continuous r x)) he x

noncomputable def circleKernelResidual (r : C(UnitAddCircle × UnitAddCircle, ℝ))
    (x y : UnitAddCircle) : ℝ :=
  (kernelMarginal volume (fun x y => r (x,y)) x -
    kernelMarginal volume (fun x y => r (x,y)) y)*r (x,y)-1

theorem circleKernelResidual_continuous (r : C(UnitAddCircle × UnitAddCircle, ℝ))
    (x : UnitAddCircle) : Continuous (circleKernelResidual r x) :=
  ((continuous_const.sub (circle_kernel_marginal_continuous r)).mul
    (circle_kernel_row_continuous r x)).sub continuous_const

theorem circle_kernel_residual_error (q r : C(UnitAddCircle × UnitAddCircle, ℝ))
    (hm : ∀ x, kernelMarginal volume (fun x y => q (x,y)) x = circleSemicircle x)
    (δ : ℝ) (hδ : 0 ≤ δ) (he : ∀ x y, |r (x,y)-q (x,y)| ≤ δ)
    (x y : UnitAddCircle) :
    |circleKernelResidual r x y - ((circleSemicircle x-circleSemicircle y)*q (x,y)-1)| ≤
      4*δ*(‖q‖+δ+1) := by
  apply kernel_residual_perturbation (fun x y => q (x,y)) (fun x y => r (x,y))
    circleSemicircle (kernelMarginal volume (fun x y => r (x,y))) ‖q‖ δ hδ
  · intro a b
    exact (Real.norm_eq_abs _).symm ▸ q.norm_coe_le_norm (a,b)
  · exact he
  · intro a
    exact abs_le.mpr (circleSemicircle_bounds a)
  · intro a
    rw [← hm a]
    exact circle_kernel_marginal_error q r δ he a

theorem circle_kernel_residual_integral_bound (q r : C(UnitAddCircle × UnitAddCircle, ℝ))
    (hm : ∀ x, kernelMarginal volume (fun x y => q (x,y)) x = circleSemicircle x)
    (δ : ℝ) (hδ : 0 ≤ δ) (he : ∀ x y, |r (x,y)-q (x,y)| ≤ δ)
    (x : UnitAddCircle) :
    (∫ y, circleKernelResidual r x y ^ 2) ≤
      2*(∫ y, ((circleSemicircle x-circleSemicircle y)*q (x,y)-1)^2) +
        2*(4*δ*(‖q‖+δ+1))^2 := by
  apply squared_integral_perturbation volume
  · apply continuous_circle_integrable
    exact (((continuous_const.sub circleSemicircle_continuous).mul
      (circle_kernel_row_continuous q x)).sub continuous_const).pow 2
  · exact continuous_circle_integrable _ ((circleKernelResidual_continuous r x).pow 2)
  · exact Filter.Eventually.of_forall (circle_kernel_residual_error q r hm δ hδ he x)

theorem circleKernelResidual_symmetric (r : C(UnitAddCircle × UnitAddCircle, ℝ))
    (ha : ∀ z, r z.swap = -r z) (x y : UnitAddCircle) :
    circleKernelResidual r y x = circleKernelResidual r x y := by
  unfold circleKernelResidual
  have h := ha (x,y)
  change r (y,x) = -r (x,y) at h
  rw [h]
  ring

noncomputable def torusRealPart (p : C(UnitAddCircle × UnitAddCircle, ℂ)) :
    C(UnitAddCircle × UnitAddCircle, ℝ) :=
  ⟨fun z => (p z).re, Complex.continuous_re.comp p.continuous⟩

theorem exists_character_kernel_small_residual (ε : ℝ) (hε : 0 < ε) :
    ∃ p ∈ torusCharacterAlgebra,
      (∀ z, (p z).im = 0) ∧ (∀ z, p z.swap = -p z) ∧
      ∀ x : UnitAddCircle,
        Real.sqrt (∫ y, circleKernelResidual (torusRealPart p) x y ^ 2) < ε ∧
        Real.sqrt (∫ y, circleKernelResidual (torusRealPart p) y x ^ 2) < ε := by
  have hε3 : 0 < ε/3 := by positivity
  obtain ⟨q,hq,ha,hm,he⟩ := exists_continuous_circle_kernel (ε/3) hε3
  let Q : C(UnitAddCircle × UnitAddCircle, ℝ) := ⟨Function.uncurry q,hq⟩
  obtain ⟨δ,hδ,_,hbudget⟩ := kernel_perturbation_budget ‖Q‖ (ε/3) (norm_nonneg _) hε3
  obtain ⟨p,hp,hreal,hanti,happrox⟩ := realAntisymmetric_character_approximation Q
    (fun z => ha z.1 z.2) δ hδ
  let R := torusRealPart p
  have hR : ∀ z, R z.swap = -R z := by
    intro z
    exact congrArg Complex.re (hanti z)
  have hd : ∀ x y, |R (x,y)-Q (x,y)| ≤ δ := fun x y => (happrox (x,y)).le
  have hmQ : ∀ x, kernelMarginal volume (fun x y => Q (x,y)) x = circleSemicircle x := hm
  have hr (x : UnitAddCircle) : Real.sqrt (∫ y, circleKernelResidual R x y ^ 2) < ε := by
    have hb := circle_kernel_residual_integral_bound Q R hmQ δ hδ.le hd x
    have ho := (Real.sqrt_lt' hε3).mp (he x).1
    have hc : 0 ≤ 4*δ*(‖Q‖+δ+1) := by positivity
    have hs : (4*δ*(‖Q‖+δ+1))^2 < (ε/3)^2 := by nlinarith
    apply (Real.sqrt_lt' hε).mpr
    change (∫ y, ((circleSemicircle x-circleSemicircle y)*Q (x,y)-1)^2) < (ε/3)^2 at ho
    nlinarith [sq_pos_of_pos hε]
  refine ⟨p,hp,hreal,hanti,fun x => ⟨hr x, ?_⟩⟩
  change Real.sqrt (∫ y, circleKernelResidual R y x ^ 2) < ε
  simp_rw [circleKernelResidual_symmetric R hR x]
  exact hr x

end CStarAbsorption
