import CStarAbsorption.RowColumnDefinite

/-! # The normed row-column tensor space -/
namespace CStarAbsorption
open Complementation

/-- A type copy separates the row-column norm from other tensor norms. -/
def RowColumnTensor (G : Type*) [Group G] := CoarseTensor (reducedGroupAlgebra G)

variable (G : Type*) [Group G]

noncomputable abbrev rowColumnAddCommGroup : AddCommGroup (RowColumnTensor G) :=
  inferInstanceAs (AddCommGroup (CoarseTensor (reducedGroupAlgebra G)))
attribute [instance] rowColumnAddCommGroup

noncomputable abbrev rowColumnModule : Module ℂ (RowColumnTensor G) :=
  inferInstanceAs (Module ℂ (CoarseTensor (reducedGroupAlgebra G)))
attribute [instance] rowColumnModule

noncomputable abbrev rowColumnNorm : Norm (RowColumnTensor G) := ⟨rowColumnSize G⟩
attribute [instance] rowColumnNorm

noncomputable def rowColumnNormCore : NormedSpace.Core ℂ (RowColumnTensor G) where
  norm_nonneg := rowColumnSize_nonneg G
  norm_smul := rowColumnSize_smul G
  norm_triangle := rowColumnSize_add_le G
  norm_eq_zero_iff := rowColumnSize_eq_zero_iff

noncomputable abbrev rowColumnNormedAddCommGroup : NormedAddCommGroup (RowColumnTensor G) :=
  NormedAddCommGroup.ofCore (rowColumnNormCore G)
attribute [instance] rowColumnNormedAddCommGroup

noncomputable abbrev rowColumnNormedSpace : NormedSpace ℂ (RowColumnTensor G) :=
  NormedSpace.ofCore (rowColumnNormCore G)
attribute [instance] rowColumnNormedSpace

theorem rowColumnTensor_norm (U : RowColumnTensor G) : ‖U‖ = rowColumnSize G U := rfl

noncomputable def rowColumnGaussian : RowColumnTensor G →L[ℂ] (ListHilbert G →L[ℂ] ListHilbert G) :=
  (gaussianTensor G).mkContinuous 1 (fun U => by
    simpa only [one_mul] using gaussianTensor_norm_le G U)

theorem rowColumnGaussian_apply (U : RowColumnTensor G) :
    rowColumnGaussian G U = gaussianTensor G U := rfl

theorem rowColumnGaussian_lower (U : RowColumnTensor G) :
    (1 / 2 : ℝ) * ‖U‖ ≤ ‖rowColumnGaussian G U‖ := gaussianTensor_lower_bound U

theorem rowColumnGaussian_norm_le : ‖rowColumnGaussian G‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro U
  simpa only [one_mul] using gaussianTensor_norm_le G U

open scoped TensorProduct
open MulOpposite

noncomputable def rowColumnLeft (a : reducedGroupAlgebra G) :
    RowColumnTensor G →L[ℂ] RowColumnTensor G :=
  (LinearMap.mulLeft ℂ (a ⊗ₜ[ℂ] (1 : (reducedGroupAlgebra G)ᵐᵒᵖ))).mkContinuous ‖a‖
    (fun U => by
      change rowColumnSize G (coarseLeft _ a U) ≤ ‖a‖ * rowColumnSize G U
      exact rowColumnSize_outer_left a U)

noncomputable def rowColumnRight (b : reducedGroupAlgebra G) :
    RowColumnTensor G →L[ℂ] RowColumnTensor G :=
  (LinearMap.mulLeft ℂ ((1 : reducedGroupAlgebra G) ⊗ₜ[ℂ] op b)).mkContinuous ‖b‖
    (fun U => by simpa only [mul_comm] using rowColumnSize_outer_right b U)

theorem rowColumnLeft_apply (a : reducedGroupAlgebra G) (U : RowColumnTensor G) :
    rowColumnLeft G a U = coarseLeft _ a U := rfl

theorem rowColumnRight_apply (b : reducedGroupAlgebra G) (U : RowColumnTensor G) :
    rowColumnRight G b U = coarseRight _ U b := rfl

theorem rowColumnLeft_norm_le (a : reducedGroupAlgebra G) : ‖rowColumnLeft G a‖ ≤ ‖a‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  exact fun U => rowColumnSize_outer_left a U

theorem rowColumnRight_norm_le (b : reducedGroupAlgebra G) : ‖rowColumnRight G b‖ ≤ ‖b‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro U
  simpa only [mul_comm] using rowColumnSize_outer_right b U

theorem rowColumnGaussian_injective : Function.Injective (rowColumnGaussian G) := by
  intro U V h
  apply sub_eq_zero.mp
  apply (gaussianTensor_eq_zero_iff (G := G) (U - V)).mp
  change rowColumnGaussian G (U - V) = 0
  rw [map_sub, h, sub_self]

theorem rowColumnGaussian_norm_comparison (U : RowColumnTensor G) :
    (1 / 2 : ℝ) * ‖U‖ ≤ ‖rowColumnGaussian G U‖ ∧
      ‖rowColumnGaussian G U‖ ≤ ‖U‖ :=
  ⟨rowColumnGaussian_lower G U, gaussianTensor_norm_le G U⟩

end CStarAbsorption
