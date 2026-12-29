import CStarAbsorption.SpatialBicommutant
import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology

/-! # Weak-operator continuity of spatial conjugation -/
namespace CStarAbsorption
open Filter
open scoped Topology
variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem spatial_matrixCoefficient (W : H ≃ₗᵢ[ℂ] K) (T : H →L[ℂ] H) (x y : K) :
    inner ℂ y (W.conjStarAlgEquiv T x) =
      inner ℂ (W.symm y) (T (W.symm x)) := by
  simpa only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, W.apply_symm_apply] using
    W.inner_map_map (W.symm y) (T (W.symm x))

noncomputable def spatialWOT (W : H ≃ₗᵢ[ℂ] K) (T : H →WOT[ℂ] H) : K →WOT[ℂ] K :=
  ContinuousLinearMapWOT.ofCLM (W.conjStarAlgEquiv T.toCLM)

theorem spatialWOT_tendsto (W : H ≃ₗᵢ[ℂ] K) {α : Type*} {l : Filter α}
    {f : α → H →WOT[ℂ] H} {T : H →WOT[ℂ] H} (h : Tendsto f l (𝓝 T)) :
    Tendsto (fun a => spatialWOT W (f a)) l (𝓝 (spatialWOT W T)) := by
  apply ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mpr
  intro x y
  simpa only [spatialWOT, ContinuousLinearMapWOT.ofCLM_apply,
    spatial_matrixCoefficient, ContinuousLinearMapWOT.toCLM_apply] using
    (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp h) (W.symm x) (W.symm y)

theorem spatialWOT_continuous (W : H ≃ₗᵢ[ℂ] K) : Continuous (spatialWOT W) :=
  continuous_iff_continuousAt.mpr (fun _ => spatialWOT_tendsto W tendsto_id)

theorem spatialWOT_symm_apply (W : H ≃ₗᵢ[ℂ] K) (T : H →WOT[ℂ] H) :
    spatialWOT W.symm (spatialWOT W T) = T := by
  ext x
  simp only [spatialWOT, ContinuousLinearMapWOT.ofCLM_apply,
    ContinuousLinearMapWOT.toCLM_apply, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.symm_symm, W.apply_symm_apply, W.symm_apply_apply]

noncomputable def spatialWOTHomeomorph (W : H ≃ₗᵢ[ℂ] K) :
    (H →WOT[ℂ] H) ≃ₜ (K →WOT[ℂ] K) where
  toFun := spatialWOT W
  invFun := spatialWOT W.symm
  left_inv := spatialWOT_symm_apply W
  right_inv := spatialWOT_symm_apply W.symm
  continuous_toFun := spatialWOT_continuous W
  continuous_invFun := spatialWOT_continuous W.symm

end CStarAbsorption
