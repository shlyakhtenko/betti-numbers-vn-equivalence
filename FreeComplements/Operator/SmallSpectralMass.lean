import FreeComplements.Operator.AmplifyingMoments
import FreeComplements.Operator.CatalanMeasure
import FreeComplements.Operator.ClosedCutoffComparison
import CStarAbsorption.CutoffIntegral
import FreeComplements.Operator.ResolventAlgebra

/-! # P05: eventual small closed-cutoff trace for the actual amplifying squares -/

namespace FreeComplements
open CStarAbsorption Complementation MeasureTheory Filter
open scoped ComplexOrder
variable {G : Type*} [Group G]

noncomputable local instance smallMassOperatorOrder (G : Type*) [Group G] :
    PartialOrder (GroupHilbert G →L[ℂ] GroupHilbert G) :=
  ContinuousLinearMap.instLoewnerPartialOrder

noncomputable local instance smallMassOperatorStarOrder (G : Type*) [Group G] :
    StarOrderedRing (GroupHilbert G →L[ℂ] GroupHilbert G) :=
  ContinuousLinearMap.instStarOrderedRing

noncomputable def smallMassPolynomial (N : ℕ) : Polynomial ℝ :=
  resolventCutoffPolynomial N ^ 2

theorem smallMassPolynomial_eval (N : ℕ) (x : ℝ) :
    (smallMassPolynomial N).eval x = (resolventCutoff N x) ^ 2 := by
  simp only [smallMassPolynomial, Polynomial.eval_pow, resolventCutoffPolynomial_eval]

theorem smallMassPolynomial_bounds (N : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 4) :
    0 ≤ (smallMassPolynomial N).eval x ∧ (smallMassPolynomial N).eval x ≤ 1 := by
  rw [smallMassPolynomial_eval]
  have hb : 0 ≤ 1 - x / 4 := by linarith [hx.2]
  have hu : 1 - x / 4 ≤ 1 := by linarith [hx.1]
  exact ⟨sq_nonneg _, pow_le_one₀ (pow_nonneg hb N) (pow_le_one₀ hb hu)⟩

theorem smallMassPolynomial_integrals_tendsto_zero :
    Tendsto (fun N : ℕ => ∫ x, (smallMassPolynomial N).eval x ∂catalanMeasure)
      atTop (nhds 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ := catalanMeasure)
    (F := fun N x => (smallMassPolynomial N).eval x) (f := fun _ => (0 : ℝ))
    (fun _ => (1 : ℝ))
    (fun N => (smallMassPolynomial N).continuous.aestronglyMeasurable)
    (integrable_const 1) (fun N => ?_) ?_
  · simpa only [integral_zero] using h
  · filter_upwards [catalanMeasure_ae_bounds] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (smallMassPolynomial_bounds N x hx).1]
    exact (smallMassPolynomial_bounds N x hx).2
  · filter_upwards [catalanMeasure_ae_bounds, catalanMeasure_ae_ne_zero] with x hx hne
    have hb : 0 ≤ 1 - x / 4 := by linarith [hx.2]
    have hu : 1 - x / 4 < 1 := by
      have : 0 < x := lt_of_le_of_ne hx.1 hne.symm
      linarith
    simpa only [smallMassPolynomial_eval, resolventCutoff,
      zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hb hu).pow 2


theorem normalizedAmplifyingSquare_nonneg (a h : G) (m : ℕ) :
    0 ≤ normalizedAmplifyingSquare a h m := by
  apply (ContinuousLinearMap.nonneg_iff_isPositive _).mpr
  unfold normalizedAmplifyingSquare
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  exact ((ContinuousLinearMap.nonneg_iff_isPositive _).mp (mul_star_self_nonneg _)).smul_of_nonneg
    ((RCLike.ofReal_nonneg (K := ℂ)).mpr (by positivity))

theorem groupVectorFunctionalCLM_re_mono {X Y : GroupHilbert G →L[ℂ] GroupHilbert G}
    (hXY : X ≤ Y) : (groupVectorFunctionalCLM G X).re ≤ (groupVectorFunctionalCLM G Y).re := by
  have hp := (ContinuousLinearMap.le_def X Y).mp hXY
  have hh := hp.re_inner_nonneg_right (groupDelta (1 : G))
  change 0 ≤ (groupVectorFunctionalCLM G (Y - X)).re at hh
  rw [map_sub, Complex.sub_re] at hh
  linarith

theorem smallMassPolynomial_trace_bound (a h : G) (m N : ℕ) {d : ℝ} (hd : 0 ≤ d)
    (hcut : ∀ x ∈ Set.Icc 0 d, (1 : ℝ) / 2 ≤ (resolventCutoff N x) ^ 2) :
    (1 / 2 : ℝ) * (groupVectorFunctionalCLM G
      (closedCutoffLimit (normalizedAmplifyingSquare a h m) d)).re ≤
      (groupVectorFunctionalCLM G
        (Polynomial.aeval (normalizedAmplifyingSquare a h m) (smallMassPolynomial N))).re := by
  have hh := closedCutoffLimit_polynomial_comparison (normalizedAmplifyingSquare a h m)
    (normalizedAmplifyingSquare_nonneg a h m) (smallMassPolynomial N)
    (c := (1 / 2 : ℝ)) hd (by norm_num)
    (fun x _ => by rw [smallMassPolynomial_eval]; positivity)
    (by simpa only [smallMassPolynomial_eval] using hcut)
  have ht := groupVectorFunctionalCLM_re_mono hh
  simpa using ht

open Filter in
theorem normalizedAmplifyingSquare_polynomial_trace_limit (a h : G)
    (hpair : Function.Injective (FreeGroup.lift (fun b : Bool => cond b a h)))
    (f : Polynomial ℝ) :
    Tendsto (fun m : ℕ => (groupVectorFunctionalCLM G
      (Polynomial.aeval (normalizedAmplifyingSquare a h m) f)).re) atTop
      (nhds (∫ x, f.eval x ∂catalanMeasure)) := by
  have ht := Complex.continuous_re.continuousAt.tendsto.comp
    (normalizedAmplifyingSquare_polynomial_moments_tendsto a h hpair f)
  simpa [catalanMeasure_polynomial_integral] using ht


theorem groupVectorFunctionalCLM_closedCutoff_real_nonneg
    (X : GroupHilbert G →L[ℂ] GroupHilbert G) (d : ℝ) :
    0 ≤ (groupVectorFunctionalCLM G (closedCutoffLimit X d)).re ∧
      (groupVectorFunctionalCLM G (closedCutoffLimit X d)).im = 0 := by
  have hp := (ContinuousLinearMap.nonneg_iff_isPositive _).mp (closedCutoffLimit_spec X d).1
  exact ⟨hp.re_inner_nonneg_right _, hp.toLinearMap.isSymmetric.im_inner_self_apply _⟩

theorem normalizedAmplifyingSquare_eventually_small_cutoff (a h : G)
    (hpair : Function.Injective (FreeGroup.lift (fun b : Bool => cond b a h)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d < 4 ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀,
      (groupVectorFunctionalCLM G (closedCutoffLimit (normalizedAmplifyingSquare a h m) d)).re
        < ε := by
  have hsmall := smallMassPolynomial_integrals_tendsto_zero.eventually
    (eventually_lt_nhds (show (0 : ℝ) < ε / 4 by positivity))
  obtain ⟨N, hN⟩ := hsmall.exists
  obtain ⟨d, hd, hd4, hcut⟩ := resolventCutoff_near_zero N
  have hlim := normalizedAmplifyingSquare_polynomial_trace_limit a h hpair (smallMassPolynomial N)
  have hbound := hlim.eventually
    (eventually_lt_nhds (show (∫ x, (smallMassPolynomial N).eval x ∂catalanMeasure) < ε / 2 by
      linarith))
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp hbound
  refine ⟨d, hd, hd4, m₀, ?_⟩
  intro m hm
  have hpoly := hm₀ m hm
  have htrace := smallMassPolynomial_trace_bound a h m N hd.le hcut
  linarith


theorem smallMassPolynomial_eval_source (N : ℕ) (x : ℝ) :
    (smallMassPolynomial N).eval x = (1 - x / 4) ^ (2 * N) := by
  rw [smallMassPolynomial_eval, resolventCutoff, ← pow_mul, Nat.mul_comm N 2]

theorem normalizedAmplifyingSquare_mem_reduced (a h : G) (m : ℕ) :
    normalizedAmplifyingSquare a h m ∈ reducedGroupAlgebra G := by
  unfold normalizedAmplifyingSquare
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  exact StarSubalgebra.smul_mem (reducedGroupAlgebra G) ((reducedGroupAlgebra G).mul_mem
    (amplifyingOperator_mem_reduced a h m)
    ((reducedGroupAlgebra G).star_mem' (amplifyingOperator_mem_reduced a h m))) _

theorem normalizedAmplifyingSquare_cutoff_mem_vonNeumann (a h : G) (m : ℕ) (d : ℝ) :
    closedCutoffLimit (normalizedAmplifyingSquare a h m) d ∈ groupVonNeumannAlgebra G := by
  exact closedCutoffLimit_mem (groupVonNeumannAlgebra G) _
    (reducedGroupAlgebra_le_vonNeumann G (normalizedAmplifyingSquare_mem_reduced a h m)) d
end FreeComplements
