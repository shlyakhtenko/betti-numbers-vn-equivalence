import Microstates.FirstSplit
import Microstates.StochasticRecovery

namespace Microstates.ChaosDensitySum
open Complementation FirstSplit CocycleRates StochasticRecovery MeasureTheory Set
open scoped ENNReal
noncomputable section
variable {G K : Type*} [Group G] [Fintype K] (c : K → G → GroupHilbert G)
    (g : G) (t : ℝ) (f : G → ℝ → ℝ)
    (hc : ∀ h, ContinuousOn (f h) (Icc 0 t))
    (hb : ∀ h s, s ∈ Icc 0 t → f h s ∈ Icc (0 : ℝ) 1)

def term (i : G × K) (s : ℝ) :=
  Real.exp (-(t-s)*‖vec c g‖^2) * weight c g i * f i.1 s

omit [Group G] in
include hc in
theorem continuous (i : G × K) : ContinuousOn (term c g t f i) (Icc 0 t) := by
  unfold term
  exact (show ContinuousOn (fun s => Real.exp (-(t-s)*‖vec c g‖^2) * weight c g i)
    (Icc 0 t) by fun_prop).mul (hc _)

omit [Group G] in
include hb in
theorem bound (i : G × K) (s : ℝ) (hs : s ∈ Icc 0 t) :
    ‖term c g t f i s‖ ≤ weight c g i := by
  have hw : 0 ≤ weight c g i := sq_nonneg _
  have hp := mul_nonneg (Real.exp_pos (-(t-s)*‖vec c g‖^2)).le hw
  unfold term
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp (hb _ _ hs).1)]
  exact (mul_le_of_le_one_right hp (hb _ _ hs).2).trans
    (mul_le_of_le_one_left hw (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr hs.2)) (sq_nonneg _))))

omit [Group G] in
include hb hc in
theorem convert_integral (ht : 0 ≤ t) :
    ENNReal.ofReal (∫ s in (0 : ℝ)..t, ∑' i, term c g t f i s) =
      FirstSplit.step c g (fun h s => ENNReal.ofReal (f h s)) t := by
  have hcont := continuousOn_tsum (continuous c g t f hc)
    (StochasticRecovery.summable c g) (bound c g t f hb)
  have hi : IntegrableOn (fun s => ∑' i, term c g t f i s) (Ioc 0 t) volume := hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hn (s : ℝ) (hs : s ∈ Icc 0 t) (i : G × K) : 0 ≤ term c g t f i s :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (hb _ _ hs).1
  rw [intervalIntegral.integral_of_le ht, ofReal_integral_eq_lintegral_ofReal hi]
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have h := Ioc_subset_Icc_self hs
    have hu : Summable (fun i => term c g t f i s) :=
      Summable.of_norm_bounded (StochasticRecovery.summable c g) fun i => bound c g t f hb i s h
    rw [ENNReal.ofReal_tsum_of_nonneg (hn s h) hu, ENNReal.tsum_prod (f := fun r j => ENNReal.ofReal (term c g t f (r,j) s))]
    unfold atom HoldingLaw.survival
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro r
    have hw (j : K) : 0 ≤ weight c g (r,j) := sq_nonneg _
    have hw' (j : K) : ENNReal.ofReal (weight c g (r,j) * f r s) = ENNReal.ofReal (weight c g (r,j)) * ENNReal.ofReal (f r s) := ENNReal.ofReal_mul (hw j)
    simp only [term, mul_assoc, ENNReal.ofReal_mul (Real.exp_pos _).le, hw']
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg
      (fun j => show 0 ≤ weight c g (r,j) from sq_nonneg _) (hasSum_fintype _).summable, tsum_fintype]
    rfl
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact tsum_nonneg (hn s (Ioc_subset_Icc_self hs))

end
end Microstates.ChaosDensitySum
