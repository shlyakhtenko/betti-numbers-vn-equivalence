import Complementation.Operator.RegularAction
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Adjoint identities for the concrete regular operators -/

namespace Complementation

theorem leftRegularOperator_adjoint {G : Type*} [Group G] (g : G) :
    (leftRegularOperator g).adjoint = leftRegularOperator g⁻¹ := by
  change (leftRegular g : GroupHilbert G →L[ℂ] GroupHilbert G).adjoint = _
  rw [LinearIsometryEquiv.adjoint_eq_symm]
  exact ContinuousLinearMap.ext (fun ξ => lp.ext (funext (fun h => by
    change ξ (g * h) = ξ (g⁻¹⁻¹ * h)
    simp)))

theorem rightRegularOperator_adjoint {G : Type*} [Group G] (g : G) :
    (rightRegularOperator g).adjoint = rightRegularOperator g⁻¹ := by
  change (rightRegular g : GroupHilbert G →L[ℂ] GroupHilbert G).adjoint = _
  rw [LinearIsometryEquiv.adjoint_eq_symm]
  exact ContinuousLinearMap.ext (fun ξ => lp.ext (funext (fun h => by
    change ξ (h * g⁻¹) = ξ (h * g⁻¹⁻¹⁻¹)
    simp)))

theorem leftRegularOperator_mul {G : Type*} [Group G] (g h : G) :
    leftRegularOperator (g * h) = leftRegularOperator g * leftRegularOperator h :=
  ContinuousLinearMap.ext (leftRegular_mul g h)

theorem rightRegularOperator_mul {G : Type*} [Group G] (g h : G) :
    rightRegularOperator (g * h) = rightRegularOperator g * rightRegularOperator h :=
  ContinuousLinearMap.ext (rightRegular_mul g h)

theorem leftRegularOperator_one {G : Type*} [Group G] :
    leftRegularOperator (1 : G) = 1 := ContinuousLinearMap.ext leftRegular_one

theorem rightRegularOperator_one {G : Type*} [Group G] :
    rightRegularOperator (1 : G) = 1 := ContinuousLinearMap.ext rightRegular_one

theorem leftRegularOperator_unitary {G : Type*} [Group G] (g : G) :
    leftRegularOperator g ∈ unitary (GroupHilbert G →L[ℂ] GroupHilbert G) := by
  simp [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, leftRegularOperator_adjoint,
    ← leftRegularOperator_mul, leftRegularOperator_one]

theorem rightRegularOperator_unitary {G : Type*} [Group G] (g : G) :
    rightRegularOperator g ∈ unitary (GroupHilbert G →L[ℂ] GroupHilbert G) := by
  simp [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, rightRegularOperator_adjoint,
    ← rightRegularOperator_mul, rightRegularOperator_one]

end Complementation
