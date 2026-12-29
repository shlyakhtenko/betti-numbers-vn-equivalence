import CStarAbsorption.CharacterProjection

/-! # Quantitative stability of kernel marginals and residuals -/
namespace CStarAbsorption

open MeasureTheory

noncomputable def kernelMarginal {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (q : X → X → ℝ) (x : X) : ℝ := 2*(∫ y, q x y ∂μ)

theorem kernelMarginal_sub_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (q r : X → X → ℝ) (δ : ℝ)
    (hq : ∀ x, Integrable (q x) μ) (hr : ∀ x, Integrable (r x) μ)
    (he : ∀ x y, |r x y-q x y| ≤ δ) (x : X) :
    |kernelMarginal μ r x-kernelMarginal μ q x| ≤ 2*δ := by
  have h : |∫ y, r x y-q x y ∂μ| ≤ δ := by
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := μ) (f := fun y => r x y-q x y) (C := δ)
        (Filter.Eventually.of_forall (fun y => by simpa only [Real.norm_eq_abs] using he x y))
  rw [integral_sub (hr x) (hq x)] at h
  unfold kernelMarginal
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

theorem kernel_residual_perturbation {X : Type*} (q r : X → X → ℝ) (f p : X → ℝ)
    (M δ : ℝ) (hδ : 0 ≤ δ)
    (hq : ∀ x y, |q x y| ≤ M) (he : ∀ x y, |r x y-q x y| ≤ δ)
    (hf : ∀ x, |f x| ≤ 2) (hp : ∀ x, |p x-f x| ≤ 2*δ) (x y : X) :
    |((p x-p y)*r x y-1)-((f x-f y)*q x y-1)| ≤ 4*δ*(M+δ+1) := by
  have hr : |r x y| ≤ M+δ := by
    have h := abs_add_le (r x y-q x y) (q x y)
    rw [sub_add_cancel] at h
    linarith [he x y, hq x y]
  have hpf : |(p x-f x)-(p y-f y)| ≤ 4*δ := by
    have h := abs_sub (p x-f x) (p y-f y)
    linarith [hp x, hp y]
  have hff : |f x-f y| ≤ 4 := by
    have h := abs_sub (f x) (f y)
    linarith [hf x, hf y]
  have hi : ((p x-p y)*r x y-1)-((f x-f y)*q x y-1) =
      ((p x-f x)-(p y-f y))*r x y + (f x-f y)*(r x y-q x y) := by ring
  rw [hi]
  calc
    _ ≤ |((p x-f x)-(p y-f y))*r x y| + |(f x-f y)*(r x y-q x y)| := abs_add_le _ _
    _ = |(p x-f x)-(p y-f y)| *|r x y| + |f x-f y| *|r x y-q x y| := by
      rw [abs_mul, abs_mul]
    _ ≤ (4*δ)*(M+δ)+4*δ := by
      exact add_le_add (mul_le_mul hpf hr (abs_nonneg _) (by positivity))
        (mul_le_mul hff (he x y) (abs_nonneg _) (by norm_num))
    _ = _ := by ring

theorem squared_integral_perturbation {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (a b : X → ℝ) (C : ℝ)
    (ha : Integrable (fun x => a x ^ 2) μ) (hb : Integrable (fun x => b x ^ 2) μ)
    (he : ∀ᵐ x ∂μ, |b x-a x| ≤ C) :
    (∫ x, b x ^ 2 ∂μ) ≤ 2*(∫ x, a x ^ 2 ∂μ)+2*C^2 := by
  have hm : ∀ᵐ x ∂μ, b x ^ 2 ≤ 2*a x ^ 2+2*C^2 := by
    filter_upwards [he] with x hx
    have hs := mul_self_le_mul_self (abs_nonneg _) hx
    rw [← pow_two, sq_abs] at hs
    nlinarith [sq_nonneg (a x-(b x-a x))]
  have h := integral_mono_ae hb ((ha.const_mul 2).add (integrable_const (2*C^2))) hm
  simp only [Pi.add_apply] at h
  rw [integral_add (ha.const_mul 2) (integrable_const (2*C^2)), integral_const_mul,
    integral_const] at h
  simpa only [probReal_univ, smul_eq_mul, one_mul] using h

theorem kernel_perturbation_budget (M η : ℝ) (hM : 0 ≤ M) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 4*δ*(M+δ+1) < η := by
  refine ⟨min 1 (η/(8*(M+2))), lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
  have hd : min 1 (η/(8*(M+2))) ≤ η/(8*(M+2)) := min_le_right _ _
  have hδ : 0 ≤ min 1 (η/(8*(M+2))) := by positivity
  have hu : min 1 (η/(8*(M+2))) ≤ 1 := min_le_left _ _
  have hv : 8*min 1 (η/(8*(M+2)))*(M+2) ≤ η := by
    have h := (le_div_iff₀ (by positivity : 0 < 8*(M+2))).mp hd
    nlinarith
  have hm := mul_nonneg hδ (sub_nonneg.mpr hu)
  nlinarith

end CStarAbsorption
