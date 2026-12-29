import Microstates.SmallBall

namespace Microstates.GaussianTail
open ProbabilityTheory MeasureTheory Real
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem linear (L : StrongDual ℝ E) {N : ℕ} (h : ‖L‖ ^ 2 ≤ N) :
    (stdGaussian E).real {x | 8 * (N:ℝ) ≤ L x} ≤ exp (-32 * (N:ℝ)) := by
  have hm := IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) L
  rw [integral_strongDual_stdGaussian,variance_dual_stdGaussian] at hm
  have hi : Integrable (fun x => exp (8 * L x)) (stdGaussian E) := by
    rw [← mgf_pos_iff, mgf_gaussianReal hm]
    exact exp_pos _
  refine (measure_ge_le_exp_mul_mgf _ (by norm_num : (0:ℝ) ≤ 8) hi).trans ?_
  rw [mgf_gaussianReal hm, ← exp_add, exp_le_exp,Real.coe_toNNReal _ (sq_nonneg _)]
  linarith

theorem sample {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → E}
    {N : ℕ} (hN : 0 < N) (hl : HasLaw X (SmallBall.scaledGaussian E N) μ)
    (L : StrongDual ℝ E) (h : ‖L‖ ^ 2 ≤ N) :
    μ.real {ω | 8 < L (X ω)} ≤ exp (-32 * (N:ℝ)) := by
  have hm : MeasurableSet {x | 8 < L x} := measurableSet_lt measurable_const L.measurable
  rw [hl.measureReal_eq (p := fun x => 8 < L x) hm, SmallBall.scaledGaussian,
    map_measureReal_apply_of_aemeasurable (by fun_prop) hm]
  refine le_trans (measureReal_mono ?_) (linear L h)
  intro x hx
  change 8 < L ((N:ℝ)⁻¹ • x) at hx
  rw [map_smul,smul_eq_mul,← div_eq_inv_mul] at hx
  exact ((lt_div_iff₀ (by positivity : 0 < (N:ℝ))).mp hx).le

end Microstates.GaussianTail
