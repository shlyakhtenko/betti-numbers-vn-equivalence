import CStarAbsorption.CorrectedResidual
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # The angular cumulative distribution for semicircle transport -/
namespace CStarAbsorption

noncomputable def semicircleAngularCDF (θ : ℝ) : ℝ :=
  (θ-Real.sin θ*Real.cos θ)/Real.pi

theorem semicircleAngularCDF_continuous : Continuous semicircleAngularCDF := by
  unfold semicircleAngularCDF
  fun_prop

theorem semicircleAngularCDF_zero : semicircleAngularCDF 0 = 0 := by
  simp [semicircleAngularCDF]

theorem semicircleAngularCDF_pi : semicircleAngularCDF Real.pi = 1 := by
  simp [semicircleAngularCDF, Real.pi_ne_zero]

theorem semicircleAngularCDF_hasDerivAt (θ : ℝ) :
    HasDerivAt semicircleAngularCDF (semicircleAngleWeight θ) θ := by
  have h := ((hasDerivAt_id θ).sub
    ((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ))).div_const Real.pi
  convert h using 1
  unfold semicircleAngleWeight
  field_simp
  nlinarith [Real.sin_sq_add_cos_sq θ]

theorem semicircleAngularCDF_strictMonoOn :
    StrictMonoOn semicircleAngularCDF (Set.Icc 0 Real.pi) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) semicircleAngularCDF_continuous.continuousOn
  intro θ hθ
  rw [interior_Icc] at hθ
  rw [(semicircleAngularCDF_hasDerivAt θ).deriv]
  unfold semicircleAngleWeight
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  positivity

theorem semicircleAngularCDF_mem_unitInterval (θ : ℝ) (hθ : θ ∈ Set.Icc 0 Real.pi) :
    semicircleAngularCDF θ ∈ Set.Icc (0 : ℝ) 1 := by
  have hm := semicircleAngularCDF_strictMonoOn.monotoneOn
  constructor
  · simpa only [semicircleAngularCDF_zero] using
      hm (show (0 : ℝ) ∈ Set.Icc 0 Real.pi from ⟨le_rfl, Real.pi_pos.le⟩) hθ hθ.1
  · simpa only [semicircleAngularCDF_pi] using
      hm hθ (show Real.pi ∈ Set.Icc 0 Real.pi from ⟨Real.pi_pos.le, le_rfl⟩) hθ.2

theorem semicircleAngularCDF_surjOn :
    Set.SurjOn semicircleAngularCDF (Set.Icc 0 Real.pi) (Set.Icc (0 : ℝ) 1) := by
  have h := intermediate_value_Icc Real.pi_pos.le
    semicircleAngularCDF_continuous.continuousOn
  simpa only [semicircleAngularCDF_zero, semicircleAngularCDF_pi] using h

theorem semicircleAngularCDF_integral (θ : ℝ) :
    (∫ x in (0 : ℝ)..θ, semicircleAngleWeight x) = semicircleAngularCDF θ := by
  simpa only [semicircleAngularCDF_zero, sub_zero] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => semicircleAngularCDF_hasDerivAt x)
      (continuous_semicircleAngleWeight.intervalIntegrable 0 θ)

noncomputable def semicircleAngularCDFOrderIso :
    Set.Icc (0 : ℝ) Real.pi ≃o Set.Icc (0 : ℝ) 1 :=
  StrictMono.orderIsoOfSurjective
    (fun θ => ⟨semicircleAngularCDF θ, semicircleAngularCDF_mem_unitInterval θ θ.property⟩)
    (fun x y h => semicircleAngularCDF_strictMonoOn x.property y.property h)
    (fun u => by
      obtain ⟨θ, hθ, he⟩ := semicircleAngularCDF_surjOn u.property
      exact ⟨⟨θ,hθ⟩, Subtype.ext he⟩)

theorem semicircleAngularCDFOrderIso_apply (θ : Set.Icc (0 : ℝ) Real.pi) :
    (semicircleAngularCDFOrderIso θ : ℝ) = semicircleAngularCDF θ := rfl

theorem semicircleAngularCDF_inverse (u : Set.Icc (0 : ℝ) 1) :
    semicircleAngularCDF (semicircleAngularCDFOrderIso.symm u) = u := by
  exact congrArg Subtype.val (semicircleAngularCDFOrderIso.apply_symm_apply u)

theorem semicircleAngularCDF_inverse_continuous :
    Continuous semicircleAngularCDFOrderIso.symm :=
  semicircleAngularCDFOrderIso.symm.continuous

noncomputable def semicircleQuantile (u : Set.Icc (0 : ℝ) 1) : ℝ :=
  2*Real.cos (semicircleAngularCDFOrderIso.symm u)

theorem semicircleQuantile_continuous : Continuous semicircleQuantile := by
  exact continuous_const.mul (Real.continuous_cos.comp
    (continuous_subtype_val.comp semicircleAngularCDF_inverse_continuous))

theorem semicircleQuantile_bounds (u : Set.Icc (0 : ℝ) 1) :
    semicircleQuantile u ∈ Set.Icc (-2 : ℝ) 2 := by
  unfold semicircleQuantile
  constructor
  · nlinarith [Real.neg_one_le_cos (semicircleAngularCDFOrderIso.symm u : ℝ)]
  · nlinarith [Real.cos_le_one (semicircleAngularCDFOrderIso.symm u : ℝ)]

theorem semicircleQuantile_cdf (θ : Set.Icc (0 : ℝ) Real.pi) :
    semicircleQuantile (semicircleAngularCDFOrderIso θ) = 2*Real.cos θ := by
  simp only [semicircleQuantile, OrderIso.symm_apply_apply]

end CStarAbsorption
