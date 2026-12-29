import Microstates.PolarField
import Microstates.PolarCovariance
import Microstates.RangeCut
import Microstates.CutDensity

/-! Trace comparison for the initial and final projections of the cut matrix.
The integrated Gram traces agree by covariance of the polar partial isometry.
The initial projection is integrable because each cut has unit mass. -/
namespace Microstates.CutLoss

open Complementation ContinuousLinearMap MeasureTheory Rectangular MatrixTrace FieldLimit
  CutNorm RangeCut

variable {G F I Ω : Type*} [Group G] [Fintype F] [Fintype I] [MeasurableSpace Ω]
local notation "HF" => PiLp 2 (fun _ : F => GroupHilbert G)
local notation "HI" => PiLp 2 (fun _ : I => GroupHilbert G)

omit [Group G] in
theorem measurable_entry {A : Ω → HF →L[ℂ] HI} (ha : Orbits A)
    (i : I) (j : F) (k h : G) :
    Measurable (fun ω => entry (A ω) i j (groupDelta h) k) := by
  classical
  simp_rw [entry_apply, ← groupDelta_inner k]
  exact ((innerSL ℂ (groupDelta k)).continuous.comp_stronglyMeasurable
    ((PiLp.continuous_apply 2 (fun _ : I => GroupHilbert G) i).comp_stronglyMeasurable
      (ha (PiLp.single 2 j (groupDelta h))))).measurable

theorem measurable_tr {A : Ω → HF →L[ℂ] HF} (ha : Orbits A) :
    Measurable (fun ω => tr (A ω)) := by
  simp only [tr, groupVectorFunctional, groupDelta_inner]
  exact Finset.measurable_sum _ fun i _ => Complex.continuous_re.measurable.comp
    (measurable_entry ha i i 1 1)

variable [Countable G] (a : CutAction.Data G Ω)
  (J : PiLp 2 (fun _ : F => GroupHilbert G) →L[ℂ] PiLp 2 (fun _ : I => GroupHilbert G))

theorem orbits : Orbits (fun ω => J.comp (diag a F ω)) :=
  Orbits.comp (A := diag a F) (B := fun _ => J) (fun _ => stronglyMeasurable_const)
    (stronglyMeasurable_diag a)

theorem orbits_adjoint : Orbits (fun ω => adjoint (J.comp (diag a F ω))) := by
  have he (ω : Ω) : adjoint (diag a F ω) = diag a F ω :=
    ((CutDensity.diag_bound a F).proj ω).isSelfAdjoint.star_eq
  simp_rw [adjoint_comp, he]
  exact fun x => stronglyMeasurable_diag a (adjoint J x)


set_option maxHeartbeats 800000 in
theorem trace_eq (hj : Equivariant J) :
    (∫⁻ ω, ENNReal.ofReal (tr ((J.comp (diag a F ω)).kerᗮ.starProjection)) ∂a.μ) =
      ∫⁻ ω, ENNReal.ofReal (tr (D J a ω)) ∂a.μ := by
  choose U hu using fun ω => PartialPolar.exists_polar (J.comp (diag a F ω))
  exact PolarCovariance.lintegral_trace_eq (U := U) (D := J) a hj hu
    (measurable_entry (PolarField.orbits_polar (orbits a J) (orbits_adjoint a J) hu))

theorem initial_trace :
    Integrable (fun ω => tr ((J.comp (diag a F ω)).kerᗮ.starProjection)) a.μ ∧
      (∫ ω, tr ((J.comp (diag a F ω)).kerᗮ.starProjection) ∂a.μ) = tr (1 - CutDensity.X a (P := J.ker.starProjection) isStarProjection_starProjection) := by
  have h1 : IsStarProjection (1 : HF →L[ℂ] HF) := IsStarProjection.one _
  have hd : Integrable (fun ω => tr (diag a F ω)) a.μ ∧
      (∫ ω, tr (diag a F ω) ∂a.μ) = tr (1 : HF →L[ℂ] HF) := by
    simpa only [one_mul, mul_one] using CutTrace.diag_trace a h1
  have hq := Density.integrable_tr (CutDensity.bound a (P := J.ker.starProjection) isStarProjection_starProjection)
  simp_rw [RangeCut.initial, tr_sub]
  refine ⟨hd.1.sub hq, ?_⟩
  rw [integral_sub hd.1 hq, hd.2, CutDensity.trace]

theorem final_trace (hj : Equivariant J) :
    Integrable (fun ω => tr (D J a ω)) a.μ ∧
      (∫ ω, tr (D J a ω) ∂a.μ) = tr (1 - CutDensity.X a (P := J.ker.starProjection) isStarProjection_starProjection) := by
  have hz : 0 ≤ᵐ[a.μ] fun ω => tr ((J.comp (diag a F ω)).kerᗮ.starProjection) :=
    Filter.Eventually.of_forall fun ω => tr_nonneg isStarProjection_starProjection.nonneg
  have hd : 0 ≤ᵐ[a.μ] fun ω => tr (D J a ω) :=
    Filter.Eventually.of_forall fun ω => tr_nonneg (D_isStar J a ω).nonneg
  obtain ⟨hi,he⟩ := initial_trace a J
  have hm := (measurable_tr ((orbits a J).closedRange (orbits_adjoint a J))).aestronglyMeasurable
    (μ := a.μ)
  have ht := trace_eq a J hj
  constructor
  · exact ⟨hm, (hasFiniteIntegral_iff_ofReal hd).mpr
      (ht ▸ (hasFiniteIntegral_iff_ofReal hz).mp hi.2)⟩
  · rw [← he, integral_eq_lintegral_of_nonneg_ae hz hi.1, ht]
    exact integral_eq_lintegral_of_nonneg_ae hd hm

theorem bound (hj : Equivariant J) (Y : Finset G)
    (hs : ∀ i j g, g ∉ Y → entry J i j (groupDelta (1 : G)) g = 0) :
    tr (J.ker.starProjection - CutDensity.X a (P := J.ker.starProjection) isStarProjection_starProjection) ≤
      tr (1 - J.ker.starProjection) * ∑ g ∈ Y, (1 - a.q g) := by
  obtain ⟨hi,he⟩ := final_trace a J hj
  have h := CutTrace.bound a Y (D J a) (R_isStar J) (D_isStar J a)
    (RangeCut.kernel J a Y (entry_mem J hj) hs) (R_mul_D J a) hi
  have hr : tr (R J) = tr (1 - J.ker.starProjection) := RangeTrace.tr_range_eq_complement hj
  rw [he, hr, tr_sub, tr_sub, sub_sub_sub_cancel_left] at h
  rwa [tr_sub, tr_sub]

end Microstates.CutLoss
