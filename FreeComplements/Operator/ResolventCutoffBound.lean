import FreeComplements.Operator.InjectiveProductCutoff
import FreeComplements.Operator.ResolventSquares

/-! # C04: exact closed-cutoff bound for a positive resolvent -/

namespace FreeComplements
open CStarAbsorption Complementation Filter
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem resolvent_closedCutoff_scalar (j : ℕ) {x d t : ℝ}
    (hx : 0 ≤ x) (hd : 0 ≤ d) (ht : 0 ≤ t) :
    (1 + t * x)⁻¹ ≤ closedCutoffScalar j d x + (1 + t * d)⁻¹ := by
  by_cases hxd : x ≤ d
  · rw [closedCutoffScalar_eq_one j hxd]
    have hle : (1 + t * x)⁻¹ ≤ (1 : ℝ) :=
      inv_le_one_of_one_le₀ (le_add_of_nonneg_right (mul_nonneg ht hx))
    have hr : 0 ≤ (1 + t * d)⁻¹ := by positivity
    linarith
  · have hle : (1 + t * x)⁻¹ ≤ (1 + t * d)⁻¹ :=
      inv_anti₀ (by positivity) (by nlinarith)
    exact hle.trans (le_add_of_nonneg_left (closedCutoffScalar_nonneg j d x))

theorem resolvent_closedCutoff_majorant (X : H →L[ℂ] H) (hX : 0 ≤ X)
    {d t : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ t) :
    Ring.inverse (1 + t • X) ≤ closedCutoffLimit X d + (1 + t * d)⁻¹ • 1 := by
  have hf : ContinuousOn (fun x : ℝ => (1 + t * x)⁻¹) (spectrum ℝ X) := by
    apply ContinuousOn.inv₀ (by fun_prop)
    intro x hx
    have hx0 := spectrum_nonneg_of_nonneg hX hx
    positivity
  have hbound (j : ℕ) : Ring.inverse (1 + t • X) ≤
      closedCutoffApprox X d j + (1 + t * d)⁻¹ • 1 := by
    rw [← resolvent_cfc_eq_inverse X hX t ht]
    have hh := (cfc_le_iff (fun x : ℝ => (1 + t * x)⁻¹)
      (fun x => closedCutoffScalar j d x + (1 + t * d)⁻¹) X hf
      ((closedCutoffScalar_continuous j d).add continuous_const).continuousOn
      (IsSelfAdjoint.of_nonneg hX)).mpr (fun x hx =>
        resolvent_closedCutoff_scalar j (spectrum_nonneg_of_nonneg hX hx) hd ht)
    simpa only [cfc_add X _ _ (closedCutoffScalar_continuous j d).continuousOn
      continuous_const.continuousOn, cfc_const _ _ (IsSelfAdjoint.of_nonneg hX),
      Algebra.algebraMap_eq_smul_one, closedCutoffApprox] using hh
  apply le_strong_limit (fun j => closedCutoffApprox X d j + (1 + t * d)⁻¹ • 1) _ _ atTop
    (Eventually.of_forall hbound)
  intro x
  exact ((closedCutoffLimit_spec X d).2.2 x).add tendsto_const_nhds


variable {G : Type*} [Group G]
noncomputable local instance resolventOperatorOrder (G : Type*) [Group G] :
    PartialOrder (GroupHilbert G →L[ℂ] GroupHilbert G) :=
  ContinuousLinearMap.instLoewnerPartialOrder
noncomputable local instance resolventOperatorStarOrder (G : Type*) [Group G] :
    StarOrderedRing (GroupHilbert G →L[ℂ] GroupHilbert G) :=
  ContinuousLinearMap.instStarOrderedRing

theorem group_resolvent_closedCutoff_trace_bound
    (X : GroupHilbert G →L[ℂ] GroupHilbert G) (hX : 0 ≤ X)
    {d t : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ t) :
    (groupVectorFunctionalCLM G (Ring.inverse (1 + t • X))).re ≤
      (groupVectorFunctionalCLM G (closedCutoffLimit X d)).re + (1 + t * d)⁻¹ := by
  have hh := groupVectorFunctionalCLM_re_mono (resolvent_closedCutoff_majorant X hX hd ht)
  have h1 : groupVectorFunctionalCLM G 1 = 1 := groupVectorFunctional_one G
  simpa only [map_add, (groupVectorFunctionalCLM G).map_smul_of_tower,
    Complex.add_re, h1, Complex.smul_re, smul_eq_mul, Complex.one_re, mul_one] using hh

theorem group_resolvent_trace_tendsto_zero_of_small_cutoffs
    (Q : ℕ → GroupHilbert G →L[ℂ] GroupHilbert G) (hQ : ∀ m, 0 ≤ Q m)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀,
      (groupVectorFunctionalCLM G (closedCutoffLimit (Q m) d)).re < ε) :
    Tendsto (fun m : ℕ =>
      (groupVectorFunctionalCLM G (Ring.inverse (1 + (m : ℝ) • Q m))).re) atTop (nhds 0) := by
  have hnonneg (m : ℕ) : 0 ≤
      (groupVectorFunctionalCLM G (Ring.inverse (1 + (m : ℝ) • Q m))).re := by
    simpa using groupVectorFunctionalCLM_re_mono
      (resolvent_inverse_nonneg (Q m) (hQ m) (m : ℝ) (by positivity))
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall (fun m => ha.trans_le (hnonneg m))
  · intro ε hε
    obtain ⟨d, hd, m₀, hm₀⟩ := hsmall (ε / 2) (by positivity)
    have hden : Tendsto (fun m : ℕ => 1 + (m : ℝ) * d) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hd)
    have hterm := tendsto_inv_atTop_zero.comp hden
    filter_upwards [eventually_ge_atTop m₀,
      hterm.eventually (eventually_lt_nhds (show (0 : ℝ) < ε / 2 by positivity))] with m hm ht
    dsimp only [Function.comp_def] at ht
    have hcut := hm₀ m hm
    have hb := group_resolvent_closedCutoff_trace_bound (Q m) (hQ m) hd.le
      (show (0 : ℝ) ≤ (m : ℝ) by positivity)
    linarith
end FreeComplements
