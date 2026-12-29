import CStarAbsorption.SpatialBicommutant
import Complementation.Operator.GroupVonNeumann

/-! Spatial transport of regular representations along group equivalences. -/
namespace CStarAbsorption
open Complementation

noncomputable def groupHilbertReindex {G H : Type*} (e : G ≃ H) (ξ : GroupHilbert G) :
    GroupHilbert H :=
  ⟨fun h => ξ (e.symm h), memℓp_gen (e.symm.summable_iff.mpr
    ((memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mp (lp.memℓp ξ)))⟩

theorem groupHilbertReindex_norm {G H : Type*} (e : G ≃ H) (ξ : GroupHilbert G) :
    ‖groupHilbertReindex e ξ‖ = ‖ξ‖ := by
  simp only [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ENNReal).toReal), groupHilbertReindex]
  exact congrArg (fun r : ℝ => r ^ (1 / (2 : ENNReal).toReal))
    (e.symm.tsum_eq (fun i : G => ‖ξ i‖ ^ (2 : ENNReal).toReal))

noncomputable def groupHilbertCongr {G H : Type*} (e : G ≃ H) :
    GroupHilbert G ≃ₗᵢ[ℂ] GroupHilbert H where
  toFun := groupHilbertReindex e
  invFun := groupHilbertReindex e.symm
  left_inv ξ := lp.ext (funext (fun g => by simp [groupHilbertReindex]))
  right_inv ξ := lp.ext (funext (fun g => by simp [groupHilbertReindex]))
  map_add' _ _ := lp.ext (funext (fun _ => rfl))
  map_smul' _ _ := lp.ext (funext (fun _ => rfl))
  norm_map' := groupHilbertReindex_norm e

theorem groupHilbertCongr_delta {G H : Type*} (e : G ≃ H) (g : G) :
    groupHilbertCongr e (groupDelta g) = groupDelta (e g) := by
  classical
  apply lp.ext
  exact funext (fun h => by simp [groupHilbertCongr, groupHilbertReindex,
    groupDelta_eq_single, lp.single_apply, Pi.single_apply, Equiv.apply_eq_iff_eq_symm_apply])

theorem groupHilbertCongr_conj {G H : Type*} [Group G] [Group H] (e : G ≃* H) (g : G) :
    (groupHilbertCongr e.toEquiv).conjStarAlgEquiv (leftRegularOperator g) =
      leftRegularOperator (e g) := by
  apply ContinuousLinearMap.ext
  intro ξ
  apply lp.ext
  funext h
  change ξ (e (g⁻¹ * e.symm h)) = ξ ((e g)⁻¹ * h)
  rw [map_mul, map_inv, e.apply_symm_apply]

theorem groupHilbertCongr_image_groupAlgebra {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) :
    (groupHilbertCongr e.toEquiv).conjStarAlgEquiv '' (groupStarAlgebra G : Set _) =
      (groupStarAlgebra H : Set _) := by
  let f : (GroupHilbert G →L[ℂ] GroupHilbert G) →⋆ₐ[ℂ]
      (GroupHilbert H →L[ℂ] GroupHilbert H) :=
    (groupHilbertCongr e.toEquiv).conjStarAlgEquiv
  change ((groupStarAlgebra G).map f : Set (GroupHilbert H →L[ℂ] GroupHilbert H)) = _
  rw [groupStarAlgebra, StarAlgHom.map_adjoin]
  have h : f '' Set.range (leftRegularOperator (G := G)) =
      Set.range (leftRegularOperator (G := H)) := by
    ext T
    constructor
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨e g, (groupHilbertCongr_conj e g).symm⟩
    · rintro ⟨h, rfl⟩
      refine ⟨leftRegularOperator (e.symm h), Set.mem_range_self _, ?_⟩
      exact (groupHilbertCongr_conj e (e.symm h)).trans
        (congrArg leftRegularOperator (e.apply_symm_apply h))
  rw [h]
  rfl

theorem groupHilbertCongr_image_groupVonNeumann {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) :
    (groupHilbertCongr e.toEquiv).conjStarAlgEquiv '' (groupVonNeumannAlgebra G : Set _) =
      (groupVonNeumannAlgebra H : Set _) :=
  spatial_image_bicommutant (groupHilbertCongr e.toEquiv) _ _
    (groupHilbertCongr_image_groupAlgebra e)

noncomputable def groupVonNeumannCongr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    (groupVonNeumannAlgebra G).toStarSubalgebra ≃⋆ₐ[ℂ]
      (groupVonNeumannAlgebra H).toStarSubalgebra :=
  operatorSubalgebraEquivOfImage (groupHilbertCongr e.toEquiv).conjStarAlgEquiv _ _
    (groupHilbertCongr_image_groupVonNeumann e)

end CStarAbsorption
