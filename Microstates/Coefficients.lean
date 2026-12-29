import Microstates.Regular

/-! The coefficient and trace conventions of §1 and the total mass in §2.2. -/
namespace Microstates.Coefficients
open Complementation

variable {G : Type*} [Group G]

noncomputable def coefficient (x : (groupVonNeumannAlgebra G).toStarSubalgebra) (g : G) : ℂ :=
  groupVectorFunctional (x.val * star (leftRegularOperator g))

theorem coefficient_eq (x : (groupVonNeumannAlgebra G).toStarSubalgebra) (g : G) :
    coefficient x g = x.val (groupDelta (1 : G)) g := by
  rw [coefficient, ContinuousLinearMap.star_eq_adjoint, leftRegularOperator_adjoint,
      groupVectorFunctional, groupDelta_inner, ContinuousLinearMap.mul_apply]
  change x.val (leftRegular g⁻¹ (groupDelta (1 : G))) 1 = _
  rw [leftRegular_delta, mul_one, groupVonNeumann_apply_delta x.property, rightRegular_apply,
      inv_inv, one_mul]

theorem parseval (x : (groupVonNeumannAlgebra G).toStarSubalgebra) :
    HasSum (fun g => ‖coefficient x g‖ ^ 2) (groupVectorFunctional (star x.val * x.val)).re := by
  simp only [coefficient_eq]
  exact Regular.trace_coefficients x

/-- The index type I may encode pairs of row and column indices.
The right side is the sum of the squared L² norms, with unnormalized matrix trace. -/
theorem total_mass {I : Type*} [Fintype I] (x : I → (groupVonNeumannAlgebra G).toStarSubalgebra) :
    HasSum (fun g => ∑ i, ‖coefficient (x i) g‖ ^ 2)
      (∑ i, (groupVectorFunctional (star (x i).val * (x i).val)).re) := by
  exact hasSum_sum (fun i _ => parseval (x i))

end Microstates.Coefficients
