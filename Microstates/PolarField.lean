import Microstates.FieldLimit
import Microstates.PartialPolar
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity

/-!
# Measurability of polar decompositions

Continuous real functions of a self-adjoint field have measurable orbits by
polynomial approximation on increasing compact intervals. To recover the polar
factor, telescope powers of a rescaling of the modulus against the given operator.
The rescaling need only work eventually at each point of the base space.
-/

namespace Microstates.PolarField

open ContinuousLinearMap Filter MeasureTheory Topology FieldLimit PartialPolar

variable {Ω H K : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [CompleteSpace H] in
theorem polynomial {T : Ω → H →L[ℂ] H} (hT : Orbits T) (p : Polynomial ℝ) :
    Orbits (fun ω => Polynomial.aeval (T ω) p) := by
  induction p using Polynomial.induction_on with
  | C r =>
    intro x
    simp only [Polynomial.aeval_C]
    exact stronglyMeasurable_const
  | add p q hp hq =>
    intro x
    simp only [map_add, add_apply]
    exact (hp x).add (hq x)
  | monomial n r _ =>
    intro x
    simp only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, mul_apply]
    exact (algebraMap ℝ (H →L[ℂ] H) r).continuous.comp_stronglyMeasurable (hT.pow _ x)

/-- A single sequence of polynomials works for all the individual spectra. -/
theorem continuous_calculus {T : Ω → H →L[ℂ] H} (hT : Orbits T)
    (hs : ∀ ω, IsSelfAdjoint (T ω)) {f : ℝ → ℝ} (hf : Continuous f) :
    Orbits (fun ω => cfc f (T ω)) := by
  choose p hp using fun n : ℕ => exists_polynomial_near_of_continuousOn
    (-(n : ℝ)) n f hf.continuousOn (1 / ((n : ℝ) + 1)) (by positivity)
  have ht (ω : Ω) :
      TendstoUniformlyOn (fun n => (p n).eval) f atTop (spectrum ℝ (T ω)) := by
    obtain ⟨r, hr⟩ := (spectrum.isCompact (𝕜 := ℝ) (T ω)).isBounded.subset_closedBall 0
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r),
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)] with n hn hne
    intro x hx
    have habs := Metric.mem_closedBall.mp (hr hx)
    rw [Real.dist_eq, sub_zero] at habs
    rw [dist_comm, Real.dist_eq]
    exact (hp n x (abs_le.mp (habs.trans hn))).trans hne
  intro x
  refine stronglyMeasurable_of_tendsto atTop (fun n => polynomial hT (p n) x)
    (tendsto_pi_nhds.mpr ?_)
  intro ω
  have ht' := tendsto_cfc_fun (ht ω) (.of_forall fun n => (p n).continuous.continuousOn)
  simp only [cfc_polynomial _ _ (hs ω)] at ht'
  exact ((continuous_eval_const x).tendsto _).comp ht'

theorem orbits_modulus {A : Ω → H →L[ℂ] K} (hA : Orbits A)
    (ha : Orbits (fun ω => adjoint (A ω))) :
    Orbits (fun ω => modulus (A ω)) := by
  have hp (ω : Ω) : 0 ≤ (adjoint (A ω)).comp (A ω) :=
    (nonneg_iff_isPositive _).mpr (A ω).isPositive_adjoint_comp_self
  simp only [modulus, CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ _ (hp _)]
  exact continuous_calculus (ha.comp hA) (fun ω => (hp ω).isSelfAdjoint)
    (NNReal.continuous_coe.comp (NNReal.continuous_sqrt.comp continuous_real_toNNReal))

/-- Measurability can be proved on the support of a positive operator by first
testing against the differences of its rescaled powers. -/
private theorem recover (T : Ω → H →L[ℂ] H) (hp : ∀ ω, 0 ≤ T ω)
    (V : Ω → H →L[ℂ] K) (v : Ω → H)
    (hz : ∀ ω, V ω ((T ω).ker.starProjection (v ω)) = 0)
    (hf : ∀ (c : ℝ) (n : ℕ), StronglyMeasurable (fun ω =>
      V ω (v ω) - V ω (((1 - c • T ω) ^ n) (v ω)))) :
    StronglyMeasurable (fun ω => V ω (v ω)) := by
  let f (m n : ℕ) (ω : Ω) :=
    V ω (v ω) - V ω (((1 - (m : ℝ)⁻¹ • T ω) ^ n) (v ω))
  refine stronglyMeasurable_of_tendsto atTop
    (f := fun m ω => limUnder atTop (fun n => f m n ω)) ?_ (tendsto_pi_nhds.mpr ?_)
  · intro m
    exact StronglyMeasurable.limUnder (f := f m) (hf (m : ℝ)⁻¹)
  intro ω
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ‖T ω‖)] with m hm
  have ht := ((V ω).continuous.tendsto _).comp (tendsto_kernel (hp ω) hm (v ω))
  have h := (tendsto_const_nhds (x := V ω (v ω))).sub ht
  rw [hz ω, sub_zero] at h
  exact h.limUnder_eq

/-- Measurable orbits pass to the partial isometry of the polar decomposition. -/
theorem orbits_polar {A U : Ω → H →L[ℂ] K} (hA : Orbits A)
    (ha : Orbits (fun ω => adjoint (A ω))) (hU : ∀ ω, IsPolar (A ω) (U ω)) :
    Orbits U := by
  intro x
  apply recover (fun ω => modulus (A ω)) (fun _ => CFC.sqrt_nonneg _) U (fun _ => x)
  · intro ω
    apply (hU ω).vanishes
    have h := (modulus (A ω)).ker.starProjection_apply_mem x
    exact (ker_modulus (A ω)).le h
  intro c n
  let R (ω : Ω) := 1 - c • modulus (A ω)
  have hr : Orbits R :=
    fun y => stronglyMeasurable_const.sub ((orbits_modulus hA ha y).const_smul' c)
  change StronglyMeasurable (fun ω => U ω x - U ω (((R ω) ^ n) x))
  induction n with
  | zero => simp only [pow_zero, one_apply, sub_self]; exact stronglyMeasurable_const
  | succ n ih =>
    have he (ω : Ω) : U ω x - U ω (((R ω) ^ (n + 1)) x) =
        (U ω x - U ω (((R ω) ^ n) x)) + c • A ω (((R ω) ^ n) x) := by
      rw [pow_succ', mul_apply]
      unfold R
      rw [sub_apply, one_apply, smul_apply, map_sub, map_smul_of_tower, (hU ω).factor,
        sub_sub_eq_add_sub, add_sub_right_comm]
    simp_rw [he]
    exact ih.add ((hA.eval (hr.pow n x)).const_smul' c)

/-- The adjoint partial isometry also has measurable orbits. -/
theorem orbits_polar_adjoint {A U : Ω → H →L[ℂ] K} (hA : Orbits A)
    (ha : Orbits (fun ω => adjoint (A ω))) (hU : ∀ ω, IsPolar (A ω) (U ω)) :
    Orbits (fun ω => adjoint (U ω)) := by
  intro y
  apply recover (fun ω => modulus (A ω)) (fun _ => CFC.sqrt_nonneg _)
    (fun _ => (1 : H →L[ℂ] H)) (fun ω => adjoint (U ω) y)
  · intro ω
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.zero_mem _)
    intro x hx
    rw [ker_modulus] at hx
    rw [sub_zero, adjoint_inner_left, (hU ω).vanishes _ hx, inner_zero_right]
  intro c n
  let R (ω : Ω) := 1 - c • modulus (A ω)
  have hr : Orbits R :=
    fun z => stronglyMeasurable_const.sub ((orbits_modulus hA ha z).const_smul' c)
  have hfactor (ω : Ω) : modulus (A ω) (adjoint (U ω) y) = adjoint (A ω) y := by
    have h : (U ω).comp (modulus (A ω)) = A ω := ContinuousLinearMap.ext (hU ω).factor
    have hs : adjoint (modulus (A ω)) = modulus (A ω) := by
      rw [← star_eq_adjoint]
      exact (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
    have h' := congrArg adjoint h
    rw [adjoint_comp, hs] at h'
    exact DFunLike.congr_fun h' y
  let v (ω : Ω) := adjoint (U ω) y
  change StronglyMeasurable (fun ω => v ω - ((R ω) ^ n) (v ω))
  induction n with
  | zero => simp only [pow_zero, one_apply, sub_self]; exact stronglyMeasurable_const
  | succ n ih =>
    have he (ω : Ω) : v ω - ((R ω) ^ (n + 1)) (v ω) =
        (v ω - ((R ω) ^ n) (v ω)) + c • ((R ω) ^ n) (adjoint (A ω) y) := by
      rw [pow_succ, mul_apply]
      unfold v R
      rw [sub_apply, one_apply, smul_apply, hfactor, map_sub, map_smul_of_tower,
        sub_sub_eq_add_sub, add_sub_right_comm]
    simp_rw [he]
    exact ih.add (((hr.pow n).eval (ha y)).const_smul' c)

end Microstates.PolarField
