import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Gaussian small balls for the packing argument

The one-dimensional Gaussian density can be bounded by its maximum against
a translated Gaussian test function. Independence gives a product bound.
The exponential test is at least one on a Euclidean ball of radius √m u.
-/

namespace Microstates.SmallBall

open MeasureTheory ProbabilityTheory Real
open scoped NNReal RealInnerProductSpace

noncomputable section

def weight (u a x : ℝ) : ℝ := exp (1 / 2 + -(x - a) ^ 2 / (2 * u ^ 2))

private theorem weight_measurable (u a : ℝ) : Measurable (weight u a) := by
  unfold weight
  fun_prop

variable {u : ℝ}

/-- The bound is uniform in the center. -/
theorem weight_integral (hu : 0 < u) (a : ℝ) :
    (∫ x, weight u a x ∂gaussianReal 0 1) ≤ exp (1 / 2) * u := by
  let v : ℝ≥0 := ⟨u ^ 2, sq_nonneg _⟩
  have hv : v ≠ 0 := by
    intro he
    have hu' : u ^ 2 = 0 := congrArg NNReal.toReal he
    exact (pow_pos hu 2).ne' hu'
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  calc
    _ ≤ ∫ x, (exp (1 / 2) * u) * gaussianPDFReal a v x := by
      apply integral_mono_of_nonneg _
        ((integrable_gaussianPDFReal a v).const_mul (exp (1 / 2) * u))
      · filter_upwards with x
        change gaussianPDFReal 0 1 x * weight u a x ≤ _
        have hg : gaussianPDFReal 0 1 x ≤ 1 / √(2 * π) := by
          simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, one_div]
          exact mul_le_of_le_one_right (by positivity)
            (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
              (neg_nonpos.mpr (sq_nonneg _)) (show (0 : ℝ) ≤ 2 by norm_num)))
        refine (mul_le_mul_of_nonneg_right hg (exp_pos _).le).trans_eq ?_
        simp only [exp_add, gaussianPDFReal, show (v : ℝ) = u ^ 2 from rfl,
          sqrt_mul (show 0 ≤ 2 * π by positivity), sqrt_sq hu.le]
        field_simp
      · exact ae_of_all _ fun x => mul_nonneg (gaussianPDFReal_nonneg 0 1 x) (exp_pos _).le
    _ = _ := by rw [integral_const_mul, integral_gaussianPDFReal_eq_one a hv, mul_one]

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ι → Ω → ℝ}

/-- A product estimate for an arbitrary translated ball. The coordinates are
independent real Gaussians of variance one. -/
theorem standard (hu : 0 < u) (hind : iIndepFun X μ)
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal 0 1) μ) (a : ι → ℝ) :
    μ.real {ω | ∑ i, (X i ω - a i) ^ 2 ≤ (Fintype.card ι : ℝ) * u ^ 2} ≤
      (exp (1 / 2) * u) ^ Fintype.card ι := by
  haveI := hind.isProbabilityMeasure
  let f (i : ι) := weight u (a i)
  let W (ω : Ω) := ∏ i, f i (X i ω)
  have hX (i : ι) := (hlaw i).aemeasurable
  have hn (ω : Ω) : 0 ≤ W ω := Finset.prod_nonneg fun i _ => (exp_pos _).le
  have hi : Integrable W μ := by
    apply Integrable.of_bound _ (exp (1 / 2) ^ Fintype.card ι)
    · filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_nonneg (hn ω)]
      refine (Finset.prod_le_prod (s := Finset.univ) (g := fun _ => exp (1 / 2))
        (f := fun i => f i (X i ω)) (fun i _ => (exp_pos _).le) ?_).trans_eq (by simp)
      intro i _
      exact exp_le_exp.mpr (add_le_of_nonpos_right
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
    · exact Finset.aestronglyMeasurable_fun_prod Finset.univ fun i _ =>
        ((weight_measurable _ _).comp_aemeasurable (hX i)).aestronglyMeasurable
  have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ hn) hi 1
  rw [one_mul] at hmk
  refine (measureReal_mono (μ := μ) ?_ (measure_ne_top μ _)).trans (hmk.trans ?_)
  · intro ω hω
    change ∑ i, (X i ω - a i) ^ 2 ≤ (Fintype.card ι : ℝ) * u ^ 2 at hω
    change 1 ≤ ∏ i, exp (1 / 2 + -(X i ω - a i) ^ 2 / (2 * u ^ 2))
    rw [← Real.exp_sum, one_le_exp_iff, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.sum_div, Finset.sum_neg_distrib]
    field_simp
    linarith
  · unfold W
    rw [hind.integral_fun_prod_comp (f := f) hX
      (fun i => (weight_measurable _ _).aestronglyMeasurable)]
    refine (Finset.prod_le_prod (s := Finset.univ) (g := fun _ => exp (1 / 2) * u)
      (fun i _ => integral_nonneg (fun _ => (exp_pos _).le)) ?_).trans_eq (by simp)
    intro i _
    change (∫ ω, f i (X i ω) ∂μ) ≤ exp (1 / 2) * u
    rw [← integral_map (hX i) (f := f i) (weight_measurable _ _).aestronglyMeasurable,
      (hlaw i).map_eq]
    exact weight_integral hu (a i)

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem coordinate_law {e : E} (he : ‖e‖ = 1) :
    HasLaw (fun x : E => ⟪e, x⟫) (gaussianReal 0 1) (stdGaussian E) where
  aemeasurable := by fun_prop
  map_eq := by
    change (stdGaussian E).map (innerSL ℝ e) = _
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, innerSL_apply_norm, he]
    simp

/-- Orthogonal coordinates of a standard Gaussian are independent. -/
theorem independent {e : ι → E} (he : Orthonormal ℝ e) :
    iIndepFun (fun i x => ⟪e i, x⟫) (stdGaussian E) := by
  apply (iIndepFun_iff_charFun_pi (fun i => (coordinate_law (he.1 i)).aemeasurable)).mpr
  intro t
  let y := ∑ i, t i • e i
  have heq (x : E) : ⟪WithLp.toLp 2 (fun i => ⟪e i, x⟫), t⟫ = ⟪x, y⟫ := by
    rw [PiLp.inner_apply, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_right, real_inner_comm (e i) x]
    rfl
  have hnorm : ‖y‖ ^ 2 = ∑ i, (t i) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simpa only [y, conj_trivial, sq] using he.inner_sum (fun i => t i) (fun i => t i) Finset.univ
  have hchar : charFun ((stdGaussian E).map
      (fun x => WithLp.toLp 2 (fun i => ⟪e i, x⟫))) t = charFun (stdGaussian E) y := by
    rw [charFun_apply, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
    simp_rw [heq]
  rw [hchar, charFun_stdGaussian, ← Complex.ofReal_pow, hnorm]
  simp_rw [fun i => (coordinate_law (he.1 i)).map_eq, charFun_gaussianReal,
    ← Complex.exp_sum, ← Complex.ofReal_pow]
  simp [Finset.sum_div, neg_div]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {N : ℕ} {l d r : ℝ} {e : ι → E} {v : ι → F} {σ : ι → ℝ} {Q : E →L[ℝ] F}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Projection onto the selected left singular directions gives a Euclidean
ball condition on the corresponding right coordinates. -/
theorem projected (hN : 0 < N) (hl : 0 < l) (hv : Orthonormal ℝ v)
    (hs : ∀ i, l ≤ σ i) (hQ : ∀ i x, ⟪v i, Q x⟫ = σ i * ⟪e i, x⟫)
    (x : E) (z : F) :
    l ^ 2 * (∑ i, (⟪e i, x⟫ - (N : ℝ) * ⟪v i, z⟫ / σ i) ^ 2) ≤
      (N : ℝ) ^ 2 * ‖Q ((N : ℝ)⁻¹ • x) - z‖ ^ 2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hv.sum_inner_products_le (s := Finset.univ) (Q ((N : ℝ)⁻¹ • x) - z)) (sq_nonneg (N : ℝ)))
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hs' := hl.trans_le (hs i)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl.le (hs i) 2)
    (sq_nonneg _)).trans_eq ?_
  rw [Real.norm_eq_abs, sq_abs, inner_sub_right, hQ, real_inner_smul_right, ← mul_pow, ← mul_pow]
  congr 1
  field_simp

/-- If there are at least dN² singular directions with singular value ≥ l,
the small-ball probability has exponent dN², uniformly in N and the center. -/
theorem small_ball (hN : 0 < N) (hl : 0 < l) (hd : 0 < d) (hr : 0 < r)
    (hm : d * (N : ℝ) ^ 2 ≤ Fintype.card ι)
    (he : Orthonormal ℝ e) (hv : Orthonormal ℝ v)
    (hs : ∀ i, l ≤ σ i) (hQ : ∀ i x, ⟪v i, Q x⟫ = σ i * ⟪e i, x⟫)
    (z : F) :
    (stdGaussian E).real {x | ‖Q ((N : ℝ)⁻¹ • x) - z‖ ≤ r} ≤
      (√(exp 1) * r / (l * √d)) ^ (d * (N : ℝ) ^ 2) := by
  let a (i : ι) := (N : ℝ) * ⟪v i, z⟫ / σ i
  let t := r / (l * √d)
  have ht : 0 < t := by unfold t; positivity
  have hh := standard ht (independent he) (fun i => coordinate_law (he.1 i)) a
  have hsub : {x | ‖Q ((N : ℝ)⁻¹ • x) - z‖ ≤ r} ⊆
      {x : E | (∑ i, (⟪e i, x⟫ - a i) ^ 2) ≤ Fintype.card ι * t ^ 2} := by
    intro x hx
    change ‖Q ((N : ℝ)⁻¹ • x) - z‖ ≤ r at hx
    apply le_of_mul_le_mul_left _ (show 0 < l ^ 2 by positivity)
    calc
      _ ≤ _ := projected hN hl hv hs hQ x z
      _ ≤ (N : ℝ) ^ 2 * r ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx _) (sq_nonneg _)
      _ = l ^ 2 * ((d * (N : ℝ) ^ 2) * t ^ 2) := by
        unfold t
        rw [div_pow, mul_pow, sq_sqrt hd.le]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hm (sq_nonneg _)) (sq_nonneg _)
  have hbase : exp (1 / 2) * t = √(exp 1) * r / (l * √d) := by
    rw [exp_half, ← mul_div_assoc]
  rw [← hbase]
  rcases le_total (exp (1 / 2) * t) 1 with hle | hge
  · refine ((measureReal_mono hsub (measure_ne_top _ _)).trans hh).trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (by positivity) hle hm
  · exact measureReal_le_one.trans (Real.one_le_rpow hge (by positivity))

/-- The standard Gaussian scaled to covariance N⁻² I. -/
def scaledGaussian (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (N : ℕ) : Measure E :=
  (stdGaussian E).map (fun x => (N : ℝ)⁻¹ • x)

instance scaled_probability (N : ℕ) : IsProbabilityMeasure (scaledGaussian E N) :=
  Measure.isProbabilityMeasure_map (by fun_prop)

variable {H : Ω → E}

/-- The same conclusion on any probability space carrying the required Gaussian. -/
theorem small_ball_of_law (hH : HasLaw H (scaledGaussian E N) μ)
    (hN : 0 < N) (hl : 0 < l) (hd : 0 < d) (hr : 0 < r)
    (hm : d * (N : ℝ) ^ 2 ≤ Fintype.card ι)
    (he : Orthonormal ℝ e) (hv : Orthonormal ℝ v)
    (hs : ∀ i, l ≤ σ i) (hQ : ∀ i x, ⟪v i, Q x⟫ = σ i * ⟪e i, x⟫)
    (z : F) :
    μ.real {ω | ‖Q (H ω) - z‖ ≤ r} ≤
      (√(exp 1) * r / (l * √d)) ^ (d * (N : ℝ) ^ 2) := by
  have hm' : MeasurableSet {x : E | ‖Q x - z‖ ≤ r} :=
    measurableSet_le (Q.continuous.sub continuous_const).norm.measurable measurable_const
  rw [hH.measureReal_eq (p := fun x => ‖Q x - z‖ ≤ r) hm', scaledGaussian,
    map_measureReal_apply_of_aemeasurable (by fun_prop) hm']
  exact small_ball hN hl hd hr hm he hv hs hQ z

/-- At r = (C + 4) ε this is the uniform small-ball hypothesis of
`Clouds.normed_finite_size`, with c = l √(d/e) / (C + 4). -/
theorem cloud_bound [CompleteSpace F] {C ε : ℝ} (hH : HasLaw H (scaledGaussian E N) μ)
    (hN : 0 < N) (hl : 0 < l) (hd : 0 < d) (hC : 0 < C + 4) (hε : 0 < ε)
    (hm : d * (N : ℝ) ^ 2 ≤ Fintype.card ι)
    (he : Orthonormal ℝ e) (hv : Orthonormal ℝ v)
    (hs : ∀ i, l ≤ σ i) (hQ : ∀ i, ContinuousLinearMap.adjoint Q (v i) = σ i • e i)
    (z : F) :
    μ.real {ω | ‖Q (H ω) - z‖ ≤ (C + 4) * ε} ≤
      (ε / (l * √(d / exp 1) / (C + 4))) ^ (d * (N : ℝ) ^ 2) := by
  have hQ' (i : ι) (x : E) : ⟪v i, Q x⟫ = σ i * ⟪e i, x⟫ := by
    rw [← Q.adjoint_inner_left, hQ, real_inner_smul_left]
  refine (small_ball_of_law hH hN hl hd (mul_pos hC hε) hm he hv hs hQ' z).trans_eq ?_
  congr 1
  rw [Real.sqrt_div hd.le]
  field_simp

end Coordinates

end

end Microstates.SmallBall
