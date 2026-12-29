import CStarAbsorption.SpatialBicommutant

/-! Exact norm identities and conjugation formulas for spatial comparison of represented algebras. -/
namespace CStarAbsorption
variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {S : StarSubalgebra ℂ (H →L[ℂ] H)} {T : StarSubalgebra ℂ (K →L[ℂ] K)}
  (E : S ≃⋆ₐ[ℂ] T) (W : H ≃ₗᵢ[ℂ] K)
  (hE : ∀ a, (E a).val = W.conjStarAlgEquiv a.val)

include hE

theorem spatialComparison_symm_apply (a : T) :
    (E.symm a).val = W.conjStarAlgEquiv.symm a.val := by
  have h := congrArg Subtype.val (E.apply_symm_apply a)
  rw [hE] at h
  exact (W.conjStarAlgEquiv.symm_apply_apply (E.symm a).val).symm.trans
    (congrArg W.conjStarAlgEquiv.symm h)

theorem spatialComparison_vacuum_difference_norm (Ω : H) (Ξ : K) (hΩ : W Ω = Ξ)
    (a b : S) : ‖((E a).val - (E b).val) Ξ‖ = ‖(a.val - b.val) Ω‖ := by
  have hi : W.symm Ξ = Ω := by rw [← hΩ, W.symm_apply_apply]
  rw [hE, hE, ← map_sub, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, hi, W.norm_map]

theorem spatialComparison_norm_sub_one (a : S) : ‖E a - 1‖ = ‖a - 1‖ := by
  rw [← map_one E, ← map_sub]
  change ‖(E (a - 1)).val‖ = ‖(a - 1).val‖
  rw [hE, StarAlgEquiv.norm_map]

theorem spatialComparison_automorphism_apply (α : S ≃⋆ₐ[ℂ] S)
    (V : H ≃ₗᵢ[ℂ] H) (hα : ∀ a, (α a).val = V.conjStarAlgEquiv a.val) (a : T) :
    (((E.symm.trans α).trans E) a).val =
      ((W.symm.trans V).trans W).conjStarAlgEquiv a.val := by
  change (E (α (E.symm a))).val = _
  rw [hE, hα, spatialComparison_symm_apply E W hE]
  apply ContinuousLinearMap.ext
  intro ξ
  rfl

theorem spatialComparison_state (Ω : H) (Ξ : K) (hΩ : W Ω = Ξ) (a : S) :
    inner ℂ Ξ ((E a).val Ξ) = inner ℂ Ω (a.val Ω) := by
  rw [hE, ← hΩ, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    W.symm_apply_apply, W.inner_map_map]

end CStarAbsorption
