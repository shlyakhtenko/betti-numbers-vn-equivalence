import Complementation.Operator.RegularAdjoint
import Mathlib.Analysis.Normed.Group.Indicator
namespace FreeComplements
open Complementation
variable {G : Type*}
/-- Mask coordinates outside a set in the actual square-summable Hilbert space. -/
noncomputable def coordinateMask (S : Set G) (ξ : GroupHilbert G) : GroupHilbert G := by
  classical
  refine ⟨fun g => if g ∈ S then ξ g else 0, ?_⟩
  apply (lp.memℓp ξ).norm.mono
  intro g
  split_ifs <;> simp

/-- The mask acts by the set indicator on coordinates. -/
theorem coordinateMask_apply (S : Set G) (ξ : GroupHilbert G) (g : G) :
    coordinateMask S ξ g = S.indicator (fun h => ξ h) g := by
  classical
  rfl

/-- Deleting coordinates cannot increase the Hilbert norm. -/
theorem coordinateMask_norm_le (S : Set G) (ξ : GroupHilbert G) :
    ‖coordinateMask S ξ‖ ≤ ‖ξ‖ := by
  apply lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0)
  intro g
  rw [coordinateMask_apply]
  exact norm_indicator_le_norm_self _ _

/-- Coordinate masking as a complex linear map. -/
noncomputable def coordinateMaskLinear (S : Set G) : GroupHilbert G →ₗ[ℂ] GroupHilbert G where
  toFun := coordinateMask S
  map_add' := by
    intro ξ η
    apply lp.ext
    funext g
    change coordinateMask S (ξ + η) g = coordinateMask S ξ g + coordinateMask S η g
    by_cases hg : g ∈ S <;> simp [coordinateMask_apply, hg]
    rfl
  map_smul' := by
    intro c ξ
    apply lp.ext
    funext g
    change coordinateMask S (c • ξ) g = c * coordinateMask S ξ g
    by_cases hg : g ∈ S <;> simp [coordinateMask_apply, hg]

/-- The bounded coordinate projection on the actual group Hilbert space. -/
noncomputable def coordinateProjection (S : Set G) : GroupHilbert G →L[ℂ] GroupHilbert G :=
  (coordinateMaskLinear S).mkContinuous 1 (fun ξ => by
    simpa only [one_mul] using coordinateMask_norm_le S ξ)

/-- The bounded projection has the stated pointwise indicator formula. -/
theorem coordinateProjection_apply (S : Set G) (ξ : GroupHilbert G) (g : G) :
    coordinateProjection S ξ g = S.indicator (fun h => ξ h) g := coordinateMask_apply S ξ g

/-- Every coordinate projection is a contraction. -/
theorem coordinateProjection_norm_le (S : Set G) : ‖coordinateProjection S‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro ξ
  simpa only [one_mul] using coordinateMask_norm_le S ξ

/-- Composition of coordinate projections corresponds to intersection. -/
theorem coordinateProjection_mul (S T : Set G) :
    coordinateProjection S * coordinateProjection T = coordinateProjection (S ∩ T) := by
  apply ContinuousLinearMap.ext
  intro ξ
  apply lp.ext
  funext g
  change coordinateProjection S (coordinateProjection T ξ) g = coordinateProjection (S ∩ T) ξ g
  by_cases hs : g ∈ S <;> by_cases ht : g ∈ T <;>
    simp [coordinateProjection_apply, hs, ht]

/-- A set and its complement give projections summing to the identity. -/
theorem coordinateProjection_add_compl (S : Set G) :
    coordinateProjection S + coordinateProjection Sᶜ = 1 := by
  apply ContinuousLinearMap.ext
  intro ξ
  apply lp.ext
  funext g
  change coordinateProjection S ξ g + coordinateProjection Sᶜ ξ g = ξ g
  by_cases hg : g ∈ S <;> simp [coordinateProjection_apply, hg]

/-- Coordinate projections are self-adjoint. -/
theorem coordinateProjection_star (S : Set G) :
    star (coordinateProjection S) = coordinateProjection S := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro ξ η
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro g
  by_cases hg : g ∈ S <;> simp [coordinateProjection_apply, hg]

/-- The empty-set projection is zero. -/
theorem coordinateProjection_empty : coordinateProjection (∅ : Set G) = 0 := by
  apply ContinuousLinearMap.ext
  intro ξ
  apply lp.ext
  funext g
  change coordinateProjection ∅ ξ g = 0
  simp [coordinateProjection_apply]

/-- Coordinate projections are idempotent. -/
theorem coordinateProjection_idempotent (S : Set G) :
    coordinateProjection S * coordinateProjection S = coordinateProjection S := by
  simpa using coordinateProjection_mul S S

/-- Disjoint coordinate supports give zero product. -/
theorem coordinateProjection_mul_of_disjoint {S T : Set G} (h : Disjoint S T) :
    coordinateProjection S * coordinateProjection T = 0 := by
  rw [coordinateProjection_mul, Set.disjoint_iff_inter_eq_empty.mp h, coordinateProjection_empty]
end FreeComplements
