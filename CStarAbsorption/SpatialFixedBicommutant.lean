import CStarAbsorption.SpatialBicommutant

/-! Spatial fixation of a set extends to its bicommutant. -/
namespace CStarAbsorption
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem spatial_fixed_bicommutant (W : H ≃ₗᵢ[ℂ] H)
    (S : Set (H →L[ℂ] H)) (hS : ∀ a ∈ S, W.conjStarAlgEquiv a = a)
    (T : H →L[ℂ] H) (hT : T ∈ Set.centralizer (Set.centralizer S)) :
    W.conjStarAlgEquiv T = T :=
  let hW : W.toContinuousLinearEquiv.toContinuousLinearMap ∈ Set.centralizer S :=
    fun a ha => ContinuousLinearMap.ext (fun x => by
      simpa only [ContinuousLinearMap.mul_apply, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
        LinearIsometryEquiv.symm_apply_apply] using
          (congrArg (fun P : H →L[ℂ] H => P (W x)) (hS a ha)).symm)
  ContinuousLinearMap.ext (fun x =>
    (DFunLike.congr_fun (hT W.toContinuousLinearEquiv.toContinuousLinearMap hW)
      (W.symm x)).trans (congrArg T (W.apply_symm_apply x)))

theorem spatial_agree_bicommutant (W V : H ≃ₗᵢ[ℂ] H)
    (S : Set (H →L[ℂ] H))
    (hS : ∀ a ∈ S, W.conjStarAlgEquiv a = V.conjStarAlgEquiv a)
    (T : H →L[ℂ] H) (hT : T ∈ Set.centralizer (Set.centralizer S)) :
    W.conjStarAlgEquiv T = V.conjStarAlgEquiv T :=
  let he : (W.trans V.symm).conjStarAlgEquiv T = T :=
    spatial_fixed_bicommutant (W.trans V.symm) S
      (fun a ha => (congrArg V.conjStarAlgEquiv.symm (hS a ha)).trans
        (V.conjStarAlgEquiv.symm_apply_apply a)) T hT
  (V.conjStarAlgEquiv.apply_symm_apply (W.conjStarAlgEquiv T)).symm.trans
    (congrArg V.conjStarAlgEquiv he)

theorem spatial_inner_bicommutant (W : H ≃ₗᵢ[ℂ] H)
    (u : unitary (H →L[ℂ] H)) (S : Set (H →L[ℂ] H))
    (hS : ∀ a ∈ S, W.conjStarAlgEquiv a = u.val * a * star u.val)
    (T : H →L[ℂ] H) (hT : T ∈ Set.centralizer (Set.centralizer S)) :
    W.conjStarAlgEquiv T = u.val * T * star u.val :=
  spatial_agree_bicommutant W (Unitary.linearIsometryEquiv u) S hS T hT

end CStarAbsorption
