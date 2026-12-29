import Microstates.SpectralTransfer
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Transfer the absolute logarithmic moment without a common spectral radius for the models.
A factor changing sign outside the approximation interval makes the polynomial a global minorant. -/
namespace Microstates.LogTransfer
open Filter Set MeasureTheory Topology Real SpectralTransfer
open scoped Polynomial ENNReal
noncomputable section

theorem minorant {B : ℝ} (hb : 0 < B) {f : ℝ → ℝ} (hf : Continuous f)
    (hn : ∀ x, 0 ≤ f x) :
    ∃ p : ℝ[X], (∀ x ≥ 0, p.eval x ≤ 2 * f x + 2) ∧
      ∀ x ∈ Icc 0 B, f x ≤ 4 * p.eval x + 2 := by
  obtain ⟨q,hq⟩ := exists_polynomial_near_of_continuousOn 0 (2*B)
    (fun x => √(f x)) hf.sqrt.continuousOn 1 one_pos
  refine ⟨(1 - Polynomial.X * Polynomial.C (2*B)⁻¹) * q^2, ?_, ?_⟩
  · intro x hx
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow, ← div_eq_mul_inv]
    by_cases h : x ≤ 2*B
    · have he := abs_lt.mp (hq x ⟨hx,h⟩)
      have hd := div_nonneg hx (by positivity : 0 ≤ 2*B)
      apply le_trans (b := q.eval x ^ 2)
      · nlinarith [mul_nonneg hd (sq_nonneg (q.eval x))]
      nlinarith [sq_sqrt (hn x),sq_nonneg (q.eval x - 2*√(f x)),
        mul_nonneg (sub_nonneg.mpr he.2.le) (sub_nonneg.mpr he.1.le)]
    · have hd := (one_le_div (by positivity : 0 < 2*B)).mpr (le_of_not_ge h)
      exact le_trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hd) (sq_nonneg _))
        (by linarith [hn x])
  · rintro x ⟨hx,h⟩
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow, ← div_eq_mul_inv]
    have he := abs_lt.mp (hq x ⟨hx,by linarith⟩)
    have hd : x / (2*B) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    nlinarith [sq_sqrt (hn x),sq_nonneg (2*q.eval x - √(f x)),
      mul_nonneg (sub_nonneg.mpr he.2.le) (sub_nonneg.mpr he.1.le),
      mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg (q.eval x))]

def cut (n : ℕ) (x : ℝ) := min (n * max x 0) |log x|

theorem continuous (n : ℕ) : Continuous (cut n) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases h : x = 0
  · subst x
    have ht : Continuous (fun x : ℝ => (n : ℝ) * max x 0) := by fun_prop
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun _ : ℝ => (0 : ℝ)) (h := fun x : ℝ => (n : ℝ) * max x 0)
    · simp [cut]
    · simpa [cut, ContinuousAt] using ht.continuousAt (x := 0)
    · intro y
      exact le_min (mul_nonneg (by positivity) (le_max_right _ _)) (abs_nonneg _)
    · exact fun y => min_le_left _ _
  exact (continuousAt_const.mul (continuousAt_id.max continuousAt_const)).min
    (Real.continuousAt_log h).abs


variable {J : Type*} {I : J → Type*} [∀ j, Fintype (I j)] {L : Filter J} [L.NeBot]
    {μ : Measure ℝ} [IsFiniteMeasure μ] {B : ℝ}
    {a : ∀ j, I j → ℝ} {w : J → ℝ}

theorem transfer (hm : Moments L w a μ) (hb : 0 < B) (hs : ∀ᵐ x ∂μ, x ∈ Icc 0 B)
    (hw : ∀ j, 0 ≤ w j) (ha : ∀ j i, 0 ≤ a j i)
    (hl : ∀ j, ∑ i, |log (a j i)| ≤ 2 * ∑ i, a j i) :
    Integrable (fun x => log (max x 0)) μ := by
  have hi {f : ℝ → ℝ} (hf : Continuous f) : Integrable f μ := by
    have h : IntegrableOn f (Icc 0 B) μ := hf.continuousOn.integrableOn_compact isCompact_Icc
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hs] at h
  have hn (n : ℕ) (x : ℝ) : 0 ≤ cut n x :=
    le_min (mul_nonneg (by positivity) (le_max_right _ _)) (abs_nonneg _)
  let C := 4 * (∫ x, x^1 ∂μ) + 2 * (∫ x, x^0 ∂μ)
  have bound (n : ℕ) : (∫ x, cut n x ∂μ) ≤ 4 * C + (∫ _ : ℝ, (2 : ℝ) ∂μ) := by
    obtain ⟨p,hp,hq⟩ := minorant hb (continuous n) (hn n)
    have h : (∫ x, p.eval x ∂μ) ≤ C := by
      apply le_of_tendsto_of_tendsto (hm.polynomial hs p)
        (((hm 1).const_mul 4).add ((hm 0).const_mul 2))
      filter_upwards with j
      have he := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
        (hp _ (ha j i)).trans (add_le_add_left (mul_le_mul_of_nonneg_left
          (show cut n (a j i) ≤ |log (a j i)| from min_le_right _ _) zero_le_two) 2)
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at he
      simp only [pow_zero,pow_one]
      have hf : (∑ i, p.eval (a j i)) ≤ 4 * (∑ i, a j i) + 2 * (∑ _ : I j, (1 : ℝ)) := by
        simp only [Finset.sum_const, nsmul_eq_mul] at he ⊢
        linarith [hl j]
      exact (mul_le_mul_of_nonneg_left hf (hw j)).trans_eq (by ring)
    have he := integral_mono_ae (hi (continuous n))
      (((hi p.continuous).const_mul 4).add (integrable_const (2 : ℝ))) <| by
        filter_upwards [hs] with x hx using hq x hx
    simp only [Pi.add_apply] at he
    rw [integral_add ((hi p.continuous).const_mul 4) (integrable_const _), integral_const_mul] at he
    linarith
  have hmbl : AEStronglyMeasurable (fun x : ℝ => log (max x 0)) μ :=
    (Real.measurable_log.comp (measurable_id.max measurable_const)).aestronglyMeasurable
  apply (integrable_norm_iff hmbl).mp
  apply integrable_of_tendsto (G := cut) _ (fun n => (continuous n).aestronglyMeasurable)
  · refine ne_of_lt (lt_of_le_of_lt (liminf_le_of_le (a := ENNReal.ofReal
      (4*C + (∫ _ : ℝ, (2 : ℝ) ∂μ))) (h := ?_)) ENNReal.ofReal_lt_top)
    intro b h
    obtain ⟨n,hn'⟩ := h.exists
    apply le_trans hn'
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hi (continuous n))]
    simp_rw [Real.norm_of_nonneg (hn n _)]
    exact ENNReal.ofReal_le_ofReal (bound n)
  · filter_upwards [hs] with x hx
    simp only [Real.norm_eq_abs,max_eq_left hx.1]
    rcases hx.1.eq_or_lt with h|h
    · subst x
      simp [cut]
    obtain ⟨m,hm'⟩ := exists_nat_gt (|log x| / x)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop m] with n hn'
    have hn'' : |log x| ≤ (n : ℝ) * max x 0 := by
      rw [max_eq_left h.le]
      exact (div_le_iff₀ h).mp (hm'.le.trans (by exact_mod_cast hn'))
    exact (min_eq_right hn'').symm

end
end Microstates.LogTransfer
