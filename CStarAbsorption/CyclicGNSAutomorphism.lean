import CStarAbsorption.SpatialWeakContinuity

/-! Spatial extension of state-preserving automorphisms in any cyclic representation. -/
namespace CStarAbsorption
variable {A H : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H)
  (hcyc : DenseRange (cyclicEvaluation ρ.toAlgHom Ω))
  (α : A ≃⋆ₐ[ℂ] A)
  (hα : ∀ a, inner ℂ Ω (ρ (α a) Ω) = inner ℂ Ω (ρ a Ω))

noncomputable def cyclicAutomorphismUnitary : H ≃ₗᵢ[ℂ] H :=
  cyclicComparison α ρ.toAlgHom ρ.toAlgHom Ω Ω hcyc hcyc
    (cyclicComparison_inner_of_state α Ω Ω ρ ρ hα)

theorem cyclicAutomorphismUnitary_vacuum :
    cyclicAutomorphismUnitary ρ Ω hcyc α hα Ω = Ω :=
  cyclicComparison_vacuum α ρ.toAlgHom ρ.toAlgHom Ω Ω hcyc hcyc
    (cyclicComparison_inner_of_state α Ω Ω ρ ρ hα)

theorem cyclicAutomorphismUnitary_spatial (a : A) :
    (cyclicAutomorphismUnitary ρ Ω hcyc α hα).conjStarAlgEquiv (ρ a) = ρ (α a) :=
  (cyclicComparison_spatial α ρ.toAlgHom ρ.toAlgHom Ω Ω hcyc hcyc
    (cyclicComparison_inner_of_state α Ω Ω ρ ρ hα) a).symm

theorem cyclicAutomorphismUnitary_image :
    (cyclicAutomorphismUnitary ρ Ω hcyc α hα).conjStarAlgEquiv ''
      (ρ.range : Set (H →L[ℂ] H)) = (ρ.range : Set (H →L[ℂ] H)) :=
  cyclicComparison_image_range α ρ.toAlgHom ρ.toAlgHom Ω Ω hcyc hcyc
    (cyclicComparison_inner_of_state α Ω Ω ρ ρ hα)

noncomputable def cyclicGNSAutomorphism :
    (operatorBicommutant ρ.range).toStarSubalgebra ≃⋆ₐ[ℂ]
      (operatorBicommutant ρ.range).toStarSubalgebra :=
  spatialBicommutantEquiv (cyclicAutomorphismUnitary ρ Ω hcyc α hα)
    ρ.range ρ.range (cyclicAutomorphismUnitary_image ρ Ω hcyc α hα)

theorem cyclicGNSAutomorphism_apply (a : (operatorBicommutant ρ.range).toStarSubalgebra) :
    (cyclicGNSAutomorphism ρ Ω hcyc α hα a).val =
      (cyclicAutomorphismUnitary ρ Ω hcyc α hα).conjStarAlgEquiv a.val := rfl

theorem cyclicAutomorphismUnitary_symm_vacuum :
    (cyclicAutomorphismUnitary ρ Ω hcyc α hα).symm Ω = Ω :=
  (congrArg (cyclicAutomorphismUnitary ρ Ω hcyc α hα).symm
    (cyclicAutomorphismUnitary_vacuum ρ Ω hcyc α hα)).symm.trans
      ((cyclicAutomorphismUnitary ρ Ω hcyc α hα).symm_apply_apply Ω)

theorem cyclicGNSAutomorphism_state
    (a : (operatorBicommutant ρ.range).toStarSubalgebra) :
    inner ℂ Ω ((cyclicGNSAutomorphism ρ Ω hcyc α hα a).val Ω) =
      inner ℂ Ω (a.val Ω) := by
  simpa only [cyclicGNSAutomorphism_apply, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    cyclicAutomorphismUnitary_symm_vacuum, cyclicAutomorphismUnitary_vacuum] using
    (cyclicAutomorphismUnitary ρ Ω hcyc α hα).inner_map_map Ω (a.val Ω)

theorem cyclicGNSAutomorphism_vacuum_norm
    (a : (operatorBicommutant ρ.range).toStarSubalgebra) :
    ‖(cyclicGNSAutomorphism ρ Ω hcyc α hα a).val Ω‖ = ‖a.val Ω‖ := by
  simp only [cyclicGNSAutomorphism_apply, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    cyclicAutomorphismUnitary_symm_vacuum, LinearIsometryEquiv.norm_map]

open Filter in
open scoped Topology in
theorem cyclicGNSAutomorphism_wot_tendsto {I : Type*} {l : Filter I}
    {f : I → (operatorBicommutant ρ.range).toStarSubalgebra}
    {a : (operatorBicommutant ρ.range).toStarSubalgebra}
    (h : Tendsto (fun i => ContinuousLinearMapWOT.ofCLM (f i).val) l
      (𝓝 (ContinuousLinearMapWOT.ofCLM a.val))) :
    Tendsto (fun i => ContinuousLinearMapWOT.ofCLM
      (cyclicGNSAutomorphism ρ Ω hcyc α hα (f i)).val) l
      (𝓝 (ContinuousLinearMapWOT.ofCLM (cyclicGNSAutomorphism ρ Ω hcyc α hα a).val)) :=
  spatialWOT_tendsto (cyclicAutomorphismUnitary ρ Ω hcyc α hα) h

end CStarAbsorption
