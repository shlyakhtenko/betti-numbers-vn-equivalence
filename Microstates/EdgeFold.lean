import Microstates.SemicirclePhase

namespace Microstates.EdgeFold
open CStarAbsorption SemicirclePhase
noncomputable section

def rank (t : ℝ) := semicircleAngularCDF (Real.arccos (t/2))
def fold (t : ℝ) := circleSemicircle (phase t)
def unfoldAbs (y : ℝ) := semicircleQuantileReal (rank y / 2)

theorem continuous_fold : Continuous fold :=
  circleSemicircle_continuous.comp continuous_phase

theorem continuous_unfoldAbs : Continuous unfoldAbs :=
  semicircleQuantileReal_continuous.comp
    ((semicircleAngularCDF_continuous.comp
      (Real.continuous_arccos.comp (by fun_prop))).div_const 2)

theorem opposite (t : ℝ) : rank (-t) = 1 - rank t := by
  unfold rank semicircleAngularCDF
  rw [neg_div,Real.arccos_neg,Real.sin_pi_sub,Real.cos_pi_sub]
  field_simp [Real.pi_ne_zero]
  ring

theorem even (t : ℝ) : fold (-t) = fold t := by
  have e : phase (-t) = -phase t := by
    change ((rank (-t) : ℝ) : UnitAddCircle) = -(rank t : UnitAddCircle)
    rw [opposite,AddCircle.coe_sub,AddCircle.coe_period,zero_sub]
  simp [fold,circleSemicircle,circleTent,e]

theorem left {t : ℝ} (ht : t ∈ Set.Icc (-2 : ℝ) 2) :
    semicircleQuantileReal (rank t) = t := by
  let θ : Set.Icc (0:ℝ) Real.pi :=
    ⟨Real.arccos (t/2),Real.arccos_nonneg _,Real.arccos_le_pi _⟩
  change semicircleQuantile (Set.projIcc 0 1 _ (semicircleAngularCDFOrderIso θ).val) = _
  rw [Set.projIcc_of_mem _ (semicircleAngularCDFOrderIso θ).property]
  change 2 * Real.cos (semicircleAngularCDFOrderIso.symm (semicircleAngularCDFOrderIso θ)) = _
  rw [OrderIso.symm_apply_apply]
  change 2 * Real.cos (Real.arccos (t/2)) = _
  rw [Real.cos_arccos (by linarith [ht.1]) (by linarith [ht.2])]
  ring

theorem right {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    rank (semicircleQuantileReal u) = u := by
  let θ := semicircleAngularCDFOrderIso.symm ⟨u,hu⟩
  have e : semicircleQuantileReal u = 2 * Real.cos θ := by
    change semicircleQuantile (Set.projIcc 0 1 _ u) = _
    rw [Set.projIcc_of_mem _ hu]
    rfl
  rw [e,rank,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    Real.arccos_cos θ.property.1 θ.property.2,semicircleAngularCDF_inverse]

theorem positive {t : ℝ} (ht : 0 ≤ t) (le : t ≤ 2) : unfoldAbs (fold t) = t := by
  have a : Real.arccos (t/2) ∈ Set.Icc (0:ℝ) Real.pi :=
    ⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩
  have b : Real.pi/2 ∈ Set.Icc (0:ℝ) Real.pi :=
    ⟨by positivity,by linarith [Real.pi_pos]⟩
  have hr : 0 ≤ rank t := (semicircleAngularCDF_mem_unitInterval _ a).1
  have m : rank t ≤ 1/2 := by
    have h := semicircleAngularCDF_strictMonoOn.monotoneOn a b
      (Real.arccos_le_pi_div_two.mpr (by positivity))
    have e : semicircleAngularCDF (Real.pi/2) = 1/2 := by
      rw [semicircleAngularCDF,Real.cos_pi_div_two,mul_zero,sub_zero]
      field_simp [Real.pi_ne_zero]
    exact h.trans_eq e
  have n : ‖phase t‖ = rank t := by
    change ‖(rank t : UnitAddCircle)‖ = _
    rw [(AddCircle.norm_coe_eq_abs_iff 1 (one_ne_zero : (1:ℝ) ≠ 0)).mpr
      (by rwa [abs_of_nonneg hr,abs_one]),abs_of_nonneg hr]
  rw [unfoldAbs,fold,circleSemicircle,right (circleTent_bounds _),circleTent,n,
    mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact left ⟨by linarith,le⟩

theorem recover {t : ℝ} (ht : t ∈ Set.Icc (-2 : ℝ) 2) : unfoldAbs (fold t) = |t| := by
  rcases le_total 0 t with h | h
  · rw [positive h ht.2,abs_of_nonneg h]
  · rw [← even,positive (neg_nonneg.mpr h) (by linarith [ht.1]),abs_of_nonpos h]

end
end Microstates.EdgeFold
