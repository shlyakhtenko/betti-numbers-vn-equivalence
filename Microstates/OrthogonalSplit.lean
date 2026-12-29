import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Orthogonal splitting of the cocycle space

For the dimension computation of Section 2.1, take K to be the cocycle space and
B the closed span of the coboundaries. The second formula identifies the projection
onto B once an isometry onto this subspace has been constructed.
-/

namespace Microstates.OrthogonalSplit

variable {W H : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (K B : Submodule ℂ W) [K.HasOrthogonalProjection]

/-- The relative orthogonal complement is closed even without assuming B ≤ K. -/
theorem hasProjection : (K ⊓ Bᗮ).HasOrthogonalProjection := by
  have hK : IsClosed (K : Set W) := by
    simpa only [Submodule.orthogonal_orthogonal] using Kᗮ.isClosed_orthogonal
  have h : IsClosed ((K ⊓ Bᗮ : Submodule ℂ W) : Set W) := hK.inter B.isClosed_orthogonal
  letI : CompleteSpace (K ⊓ Bᗮ : Submodule ℂ W) := h.completeSpace_coe
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace _

attribute [local instance] hasProjection
variable [B.HasOrthogonalProjection]

/-- Split the projection as the sum of the two orthogonal summands. -/
theorem projection_split (hBK : B ≤ K) :
    K.starProjection = B.starProjection + (K ⊓ Bᗮ).starProjection := by
  apply ContinuousLinearMap.ext
  intro x
  rw [ContinuousLinearMap.add_apply, ← sub_eq_iff_eq_add', eq_comm]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · refine ⟨K.sub_mem (K.starProjection_apply_mem x) (hBK (B.starProjection_apply_mem x)), ?_⟩
    have h : B.starProjection (K.starProjection x) = B.starProjection x :=
      DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le hBK) x
    rw [← h]
    exact Submodule.sub_starProjection_mem_orthogonal _
  · intro y hy
    rw [sub_sub_eq_add_sub, add_sub_right_comm, inner_add_left,
      Submodule.starProjection_inner_eq_zero x y hy.1, hy.2 _ (B.starProjection_apply_mem x),
      add_zero]

/-- The range projection of an isometry U onto B is U U*. -/
theorem projection_of_isometry (U : H →ₗᵢ[ℂ] W) (h : Set.range U = (B : Set W)) :
    B.starProjection = U.toContinuousLinearMap.comp
      (ContinuousLinearMap.adjoint U.toContinuousLinearMap) := by
  apply ContinuousLinearMap.ext
  intro x
  change B.starProjection x = U (ContinuousLinearMap.adjoint U.toContinuousLinearMap x)
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact show U _ ∈ (B : Set W) from h ▸ Set.mem_range_self _
  · intro y hy
    obtain ⟨v, rfl⟩ := show y ∈ Set.range U by rw [h]; exact hy
    rw [inner_sub_left, U.inner_map_map, ContinuousLinearMap.adjoint_inner_left]
    exact sub_self _

end Microstates.OrthogonalSplit
