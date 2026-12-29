import CStarAbsorption.SeriesContinuity

/-! # Quadratic remainder bounds for the exponential series -/
namespace CStarAbsorption

theorem radial_power_tail_bound (x R : ℝ) (hx : 0 ≤ x) (hR : 0 < R)
    (hxR : x ≤ R) (n : ℕ) :
    x ^ (n + 2) ≤ (x ^ 2 / R ^ 2) * R ^ (n + 2) := by
  have he : (x ^ 2 / R ^ 2) * R ^ (n + 2) = x ^ 2 * R ^ n := by
    rw [pow_add]
    field_simp
  rw [he, pow_add]
  simpa only [mul_comm] using
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxR n) (sq_nonneg x)

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]

omit [CompleteSpace B] in
theorem exponentialSeries_tail_term_bound (u : ℕ → B) (z : ℂ) (R : ℝ)
    (hR : 0 < R) (hz : ‖z‖ ≤ R) (n : ℕ) :
    ‖(z ^ (n + 2) / ((n + 2).factorial : ℂ)) • u (n + 2)‖ ≤
      (‖z‖ ^ 2 / R ^ 2) *
        (R ^ (n + 2) / ((n + 2).factorial : ℝ) * ‖u (n + 2)‖) := by
  simp only [norm_smul, norm_div, norm_pow, Complex.norm_natCast]
  have h := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (radial_power_tail_bound ‖z‖ R (norm_nonneg z) hR hz n)
      (show (0 : ℝ) ≤ (n + 2).factorial by positivity)) (norm_nonneg (u (n + 2)))
  convert h using 1; ring

omit [CompleteSpace B] in
theorem exponentialSeries_tail_bound (u : ℕ → B) (z : ℂ) (R : ℝ)
    (hR : 0 < R) (hz : ‖z‖ ≤ R)
    (h : Summable (fun n => R ^ n / (n.factorial : ℝ) * ‖u n‖)) :
    ‖∑' n : ℕ, (z ^ (n + 2) / ((n + 2).factorial : ℂ)) • u (n + 2)‖ ≤
      (‖z‖ ^ 2 / R ^ 2) *
        ∑' n : ℕ, R ^ (n + 2) / ((n + 2).factorial : ℝ) * ‖u (n + 2)‖ := by
  have ht := (summable_nat_add_iff 2).mpr h
  exact tsum_of_norm_bounded (ht.hasSum.mul_left (‖z‖ ^ 2 / R ^ 2))
    (exponentialSeries_tail_term_bound u z R hR hz)

omit [CompleteSpace B] in
theorem exponentialSeries_norm_summable (u : ℕ → B) (z : ℂ) (R : ℝ)
    (hz : ‖z‖ ≤ R)
    (h : Summable (fun n => R ^ n / (n.factorial : ℝ) * ‖u n‖)) :
    Summable (fun n : ℕ => ‖(z ^ n / (n.factorial : ℂ)) • u n‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ h
  intro n
  simp only [norm_smul, norm_div, norm_pow, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hz n) (by positivity))
    (norm_nonneg _)

theorem exponentialSeries_remainder_eq (u : ℕ → B) (z : ℂ)
    (h : Summable (fun n : ℕ => ‖(z ^ n / (n.factorial : ℂ)) • u n‖)) :
    (∑' n : ℕ, (z ^ n / (n.factorial : ℂ)) • u n) - u 0 - z • u 1 =
      ∑' n : ℕ, (z ^ (n + 2) / ((n + 2).factorial : ℂ)) • u (n + 2) := by
  have hs := h.of_norm.sum_add_tsum_nat_add 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, pow_one,
    Nat.factorial_one] at hs
  rw [← hs]
  abel

theorem exponentialSeries_remainder_bound (u : ℕ → B) (z : ℂ) (R : ℝ)
    (hR : 0 < R) (hz : ‖z‖ ≤ R)
    (h : Summable (fun n => R ^ n / (n.factorial : ℝ) * ‖u n‖)) :
    ‖(∑' n : ℕ, (z ^ n / (n.factorial : ℂ)) • u n) - u 0 - z • u 1‖ ≤
      (‖z‖ ^ 2 / R ^ 2) *
        ∑' n : ℕ, R ^ (n + 2) / ((n + 2).factorial : ℝ) * ‖u (n + 2)‖ := by
  rw [exponentialSeries_remainder_eq u z (exponentialSeries_norm_summable u z R hz h)]
  exact exponentialSeries_tail_bound u z R hR hz h

end CStarAbsorption
