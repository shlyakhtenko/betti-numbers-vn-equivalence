import CStarAbsorption.TransitionImplementer

/-! Quantitative transition identities for the converse CAAP implication. -/
namespace CStarAbsorption
variable {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [CStarAlgebra B]

theorem caapTransition_sub_norm (φ ψ : A ≃⋆ₐ[ℂ] B) (x : B) (a : A) :
    ‖(ψ.symm.trans φ) x - φ a‖ = ‖x - ψ a‖ := by
  simpa only [map_sub, StarAlgEquiv.trans_apply, StarAlgEquiv.symm_apply_apply] using
    (StarAlgEquiv.norm_map (ψ.symm.trans φ) (x - ψ a))

theorem caapTransition_trace (φ ψ : A ≃⋆ₐ[ℂ] B) (ι : A → B) (τ : B → ℂ)
    (hφ : ∀ a, τ (φ a) = τ (ι a)) (hψ : ∀ a, τ (ψ a) = τ (ι a)) (x : B) :
    τ ((ψ.symm.trans φ) x) = τ x :=
  (hφ (ψ.symm x)).trans ((hψ (ψ.symm x)).symm.trans
    (congrArg τ (ψ.apply_symm_apply x)))

theorem caapTransition_fixed (φ ψ : A ≃⋆ₐ[ℂ] B) (ι : A → B) (a : A)
    (hφ : φ a = ι a) (hψ : ψ a = ι a) : (ψ.symm.trans φ) (ι a) = ι a :=
  (congrArg (ψ.symm.trans φ) hψ.symm).trans
    ((congrArg φ (ψ.symm_apply_apply a)).trans hφ)

theorem caapTransition_displacement (φ ψ : A ≃⋆ₐ[ℂ] B) (ι : A → B) (a : A)
    {δ ε : ℝ} (hψ : ‖ψ a - ι a‖ < δ) (hφ : ‖φ a - ι a‖ < ε) :
    ‖(ψ.symm.trans φ) (ι a) - ι a‖ < δ + ε :=
  (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt (add_lt_add
    (((caapTransition_sub_norm φ ψ (ι a) a).trans (norm_sub_rev _ _)).trans_lt hψ) hφ)

theorem caapTransition_target_norm (φ ψ : A ≃⋆ₐ[ℂ] B) (ι : A → B) (z : B) :
    ‖(ψ.symm.trans φ) (ι (φ.symm z)) - z‖ = ‖ψ (φ.symm z) - ι (φ.symm z)‖ :=
  (congrArg (fun t => ‖(ψ.symm.trans φ) (ι (φ.symm z)) - t‖)
    (φ.apply_symm_apply z).symm).trans
    ((caapTransition_sub_norm φ ψ (ι (φ.symm z)) (φ.symm z)).trans (norm_sub_rev _ _))

end CStarAbsorption
