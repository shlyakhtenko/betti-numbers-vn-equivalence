import Complementation.Operator.GroupCommutation

/-! # The identity-vector functional and its faithful square values -/

namespace Complementation

noncomputable def groupVectorFunctional {G : Type*} [Group G]
    (x : GroupHilbert G →L[ℂ] GroupHilbert G) : ℂ :=
  inner ℂ (groupDelta (1 : G)) (x (groupDelta (1 : G)))

theorem groupVectorFunctional_one (G : Type*) [Group G] :
    groupVectorFunctional (1 : GroupHilbert G →L[ℂ] GroupHilbert G) = 1 := by
  simp [groupVectorFunctional, inner_self_eq_norm_sq_to_K, groupDelta_norm]

theorem groupVectorFunctional_add {G : Type*} [Group G]
    (x y : GroupHilbert G →L[ℂ] GroupHilbert G) :
    groupVectorFunctional (x + y) = groupVectorFunctional x + groupVectorFunctional y := by
  simp only [groupVectorFunctional, ContinuousLinearMap.add_apply, inner_add_right]

theorem groupVectorFunctional_smul {G : Type*} [Group G]
    (c : ℂ) (x : GroupHilbert G →L[ℂ] GroupHilbert G) :
    groupVectorFunctional (c • x) = c * groupVectorFunctional x := by
  simp only [groupVectorFunctional, ContinuousLinearMap.smul_apply, inner_smul_right]

theorem groupVectorFunctional_star_mul {G : Type*} [Group G]
    (x y : GroupHilbert G →L[ℂ] GroupHilbert G) :
    groupVectorFunctional (star x * y) =
      inner ℂ (x (groupDelta (1 : G))) (y (groupDelta (1 : G))) := by
  simp only [groupVectorFunctional, ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

theorem groupVectorFunctional_square_re {G : Type*} [Group G]
    (x : GroupHilbert G →L[ℂ] GroupHilbert G) :
    (groupVectorFunctional (star x * x)).re = ‖x (groupDelta (1 : G))‖ ^ 2 := by
  rw [groupVectorFunctional_star_mul]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

theorem groupVectorFunctional_square_nonneg {G : Type*} [Group G]
    (x : GroupHilbert G →L[ℂ] GroupHilbert G) :
    0 ≤ (groupVectorFunctional (star x * x)).re := by
  rw [groupVectorFunctional_square_re]
  exact sq_nonneg _

theorem groupVectorFunctional_square_eq_zero_iff {G : Type*} [Group G]
    {x : GroupHilbert G →L[ℂ] GroupHilbert G} (hx : x ∈ groupVonNeumannAlgebra G) :
    groupVectorFunctional (star x * x) = 0 ↔ x = 0 := by
  rw [groupVectorFunctional_star_mul, inner_self_eq_zero]
  exact ⟨fun h => groupVonNeumann_ext hx
    (groupVonNeumannAlgebra G).toStarSubalgebra.zero_mem h, fun h => h ▸ rfl⟩

theorem groupVectorFunctional_norm_le {G : Type*} [Group G]
    (x : GroupHilbert G →L[ℂ] GroupHilbert G) : ‖groupVectorFunctional x‖ ≤ ‖x‖ := by
  calc
    ‖groupVectorFunctional x‖ ≤ ‖x (groupDelta (1 : G))‖ := by
      simpa only [groupVectorFunctional, groupDelta_norm, one_mul] using
        norm_inner_le_norm (𝕜 := ℂ) (groupDelta (1 : G)) (x (groupDelta (1 : G)))
    _ ≤ ‖x‖ := by
      simpa only [groupDelta_norm, mul_one] using x.le_opNorm (groupDelta (1 : G))

noncomputable def groupVectorFunctionalCLM (G : Type*) [Group G] :
    (GroupHilbert G →L[ℂ] GroupHilbert G) →L[ℂ] ℂ :=
  ({ toFun := groupVectorFunctional
     map_add' := groupVectorFunctional_add
     map_smul' := groupVectorFunctional_smul } :
    (GroupHilbert G →L[ℂ] GroupHilbert G) →ₗ[ℂ] ℂ).mkContinuous 1
      (fun x => by simpa only [one_mul] using groupVectorFunctional_norm_le x)

theorem groupVectorFunctionalCLM_apply {G : Type*} [Group G]
    (x : GroupHilbert G →L[ℂ] GroupHilbert G) :
    groupVectorFunctionalCLM G x = groupVectorFunctional x := rfl

end Complementation
