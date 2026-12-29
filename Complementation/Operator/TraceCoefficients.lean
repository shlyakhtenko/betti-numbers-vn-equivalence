import Complementation.Operator.VectorFunctional

/-! # Adjoint coefficients for the concrete group algebra -/

namespace Complementation

theorem groupVonNeumann_adjoint_coefficient {G : Type*} [Group G]
    {x : GroupHilbert G →L[ℂ] GroupHilbert G} (hx : x ∈ groupVonNeumannAlgebra G) (g : G) :
    (star x (groupDelta (1 : G))) g = star ((x (groupDelta (1 : G))) g⁻¹) := by
  rw [← groupDelta_inner, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]
  rw [← inner_conj_symm (𝕜 := ℂ) (x (groupDelta g)) (groupDelta (1 : G)),
    groupDelta_inner, groupVonNeumann_apply_delta hx, rightRegular_apply, one_mul]
  rfl

theorem groupVectorFunctional_mul_sum {G : Type*} [Group G]
    {x : GroupHilbert G →L[ℂ] GroupHilbert G} (hx : x ∈ groupVonNeumannAlgebra G)
    (y : GroupHilbert G →L[ℂ] GroupHilbert G) :
    groupVectorFunctional (x * y) =
      ∑' g : G, (x (groupDelta (1 : G))) g⁻¹ * (y (groupDelta (1 : G))) g := by
  calc
    groupVectorFunctional (x * y) =
        inner ℂ (star x (groupDelta (1 : G))) (y (groupDelta (1 : G))) := by
      simpa only [star_star] using groupVectorFunctional_star_mul (star x) y
    _ = _ := by
      simp only [lp.inner_eq_tsum, RCLike.inner_apply', starRingEnd_apply,
        groupVonNeumann_adjoint_coefficient hx, star_star]

theorem groupVectorFunctional_mul_summable {G : Type*} [Group G]
    {x : GroupHilbert G →L[ℂ] GroupHilbert G} (hx : x ∈ groupVonNeumannAlgebra G)
    (y : GroupHilbert G →L[ℂ] GroupHilbert G) :
    Summable (fun g : G =>
      (x (groupDelta (1 : G))) g⁻¹ * (y (groupDelta (1 : G))) g) := by
  simpa only [RCLike.inner_apply', starRingEnd_apply,
    groupVonNeumann_adjoint_coefficient hx, star_star] using
      lp.summable_inner (𝕜 := ℂ) (star x (groupDelta (1 : G))) (y (groupDelta (1 : G)))

theorem groupVectorFunctional_tracial {G : Type*} [Group G]
    {x y : GroupHilbert G →L[ℂ] GroupHilbert G}
    (hx : x ∈ groupVonNeumannAlgebra G) (hy : y ∈ groupVonNeumannAlgebra G) :
    groupVectorFunctional (x * y) = groupVectorFunctional (y * x) := by
  rw [groupVectorFunctional_mul_sum hx, groupVectorFunctional_mul_sum hy]
  simpa only [Equiv.inv_apply, inv_inv, mul_comm] using
    (Equiv.inv G).tsum_eq (fun g : G =>
      (y (groupDelta (1 : G))) g⁻¹ * (x (groupDelta (1 : G))) g)

end Complementation
