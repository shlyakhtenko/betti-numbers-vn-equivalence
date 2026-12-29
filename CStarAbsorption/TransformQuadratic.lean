import CStarAbsorption.CreationResolvent
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Disk roots and the semicircle transform quadratic identity -/
namespace CStarAbsorption

theorem exists_reciprocal_root_pair (z : ℂ) :
    ∃ u v : ℂ, u*v = 1 ∧ u+v = z := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (z^2-4) (by norm_num : 0 < (2 : ℕ))
  refine ⟨(z+s)/2, (z-s)/2, ?_, ?_⟩
  · linear_combination -hs/4
  · ring

theorem norm_ne_one_of_upperHalfPlane_parameter (z w : ℂ)
    (hz : 0 < z.im) (he : z = w+w⁻¹) : ‖w‖ ≠ 1 := by
  intro hn
  have hsq : Complex.normSq w = 1 := by rw [Complex.normSq_eq_norm_sq, hn]; norm_num
  have hi := congrArg Complex.im he
  rw [Complex.add_im, Complex.inv_im, hsq, div_one] at hi
  linarith

theorem exists_upperHalfPlane_disk_parameter (z : ℂ) (hz : 0 < z.im) :
    ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ < 1 ∧ z = w+w⁻¹ := by
  obtain ⟨u,v,hprod,hsum⟩ := exists_reciprocal_root_pair z
  have hu : u ≠ 0 := by intro he; simp [he] at hprod
  have hv : v ≠ 0 := by intro he; simp [he] at hprod
  have hvi : v = u⁻¹ := by
    calc v = u⁻¹*(u*v) := by rw [← mul_assoc, inv_mul_cancel₀ hu, one_mul]
         _ = u⁻¹ := by rw [hprod, mul_one]
  have hui : u = v⁻¹ := by rw [hvi, inv_inv]
  have hzu : z = u+u⁻¹ := by rw [← hsum, ← hvi]
  have hzv : z = v+v⁻¹ := by rw [← hsum, ← hui, add_comm]
  by_cases hlt : ‖u‖ < 1
  · exact ⟨u,hu,hlt,hzu⟩
  · have hgt : 1 < ‖u‖ := lt_of_le_of_ne (le_of_not_gt hlt)
      (norm_ne_one_of_upperHalfPlane_parameter z u hz hzu).symm
    refine ⟨v,hv,?_,hzv⟩
    rw [hvi, norm_inv]
    exact inv_lt_one_of_one_lt₀ hgt

theorem semicircleTransform_quadratic (z : ℂ) (hz : 0 < z.im) :
    semicircleTransform z ^ 2-z*semicircleTransform z+1 = 0 := by
  obtain ⟨w,hw0,hw,hzw⟩ := exists_upperHalfPlane_disk_parameter z hz
  rw [semicircleTransform_of_disk_parameter z w hz hw hw0 hzw, hzw]
  field_simp
  ring

theorem semicircleTransform_discriminant (z : ℂ) (hz : 0 < z.im) :
    (z-2*semicircleTransform z)^2 = z^2-4 := by
  have h := semicircleTransform_quadratic z hz
  linear_combination 4*h

theorem complex_discriminant_real_bound (x t : ℝ) (ht : 0 < t)
    (hx : x ∈ Set.Icc (-2 : ℝ) 2) (d : ℂ)
    (hd : d^2 = ((x : ℂ)+(t : ℂ)*Complex.I)^2-4) : d.re^2 ≤ 2*t := by
  have hr := congrArg Complex.re hd
  have hi := congrArg Complex.im hd
  simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add,
    sub_zero, Complex.re_ofNat, Complex.im_ofNat] at hr hi
  have hr2 := congrArg (fun r : ℝ => r^2) hr
  have hi2 := congrArg (fun r : ℝ => r^2) hi
  have he : (d.re^2+d.im^2)^2 = (4+t^2-x^2)^2+4*x^2*t^2 := by
    nlinarith [hr2,hi2]
  have hs : Real.sqrt ((4+t^2-x^2)^2+4*x^2*t^2) = d.re^2+d.im^2 := by
    rw [← he, Real.sqrt_sq (by positivity)]
  have hb := regularized_discriminant_bound t x ht hx
  rw [hs] at hb
  nlinarith

theorem kernelMarginalDefect_sq_le (t x : ℝ) (ht : 0 < t)
    (hx : x ∈ Set.Icc (-2 : ℝ) 2) :
    (kernelMarginalDefect semicircleMeasure t x)^2 ≤ 2*t := by
  have hz : 0 < ((x : ℂ)+(t : ℂ)*Complex.I).im := by simpa using ht
  have h := complex_discriminant_real_bound x t ht hx _
    (semicircleTransform_discriminant _ hz)
  rw [kernelMarginalDefect_transform x t ht]
  simpa only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
    mul_zero, zero_mul, sub_zero, add_zero] using h

theorem kernelMarginalDefect_abs_le (t x : ℝ) (ht : 0 < t)
    (hx : x ∈ Set.Icc (-2 : ℝ) 2) :
    |kernelMarginalDefect semicircleMeasure t x| ≤ Real.sqrt (2*t) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (kernelMarginalDefect_sq_le t x ht hx)

theorem kernelMarginalDefect_uniform_small (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
      ∀ x ∈ Set.Icc (-2 : ℝ) 2, |kernelMarginalDefect semicircleMeasure t x| < ε := by
  refine ⟨ε^2/2, by positivity, ?_⟩
  intro t ht hδ x hx
  have h := kernelMarginalDefect_sq_le t x ht hx
  have hs := sq_abs (kernelMarginalDefect semicircleMeasure t x)
  nlinarith [abs_nonneg (kernelMarginalDefect semicircleMeasure t x)]

theorem kernelMarginalCorrection_abs_le (t x y : ℝ) (ht : 0 < t)
    (hx : x ∈ Set.Icc (-2 : ℝ) 2) (hy : y ∈ Set.Icc (-2 : ℝ) 2) :
    |(x-y)*(kernelMarginalDefect semicircleMeasure t x -
      kernelMarginalDefect semicircleMeasure t y)/2| ≤ 4*Real.sqrt (2*t) := by
  have hxy : |x-y| ≤ 4 := abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  have hh : |kernelMarginalDefect semicircleMeasure t x -
      kernelMarginalDefect semicircleMeasure t y| ≤ 2*Real.sqrt (2*t) := by
    have h := abs_sub (kernelMarginalDefect semicircleMeasure t x)
      (kernelMarginalDefect semicircleMeasure t y)
    linarith [kernelMarginalDefect_abs_le t x ht hx, kernelMarginalDefect_abs_le t y ht hy]
  rw [abs_div, abs_mul]
  norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hprod := mul_le_mul hxy hh (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)
  linarith

end CStarAbsorption
