import Complementation.Operator.HilbertReindex
import Mathlib.Algebra.Group.Units.Equiv

/-! # Left and right translations on the group Hilbert space -/

namespace Complementation

noncomputable def leftRegular {G : Type*} [Group G] (g : G) :
    GroupHilbert G ≃ₗᵢ[ℂ] GroupHilbert G := hilbertPermutation (Equiv.mulLeft g)

noncomputable def rightRegular {G : Type*} [Group G] (g : G) :
    GroupHilbert G ≃ₗᵢ[ℂ] GroupHilbert G := hilbertPermutation (Equiv.mulRight g⁻¹)

theorem leftRegular_apply {G : Type*} [Group G] (g h : G) (ξ : GroupHilbert G) :
    leftRegular g ξ h = ξ (g⁻¹ * h) := rfl

theorem rightRegular_apply {G : Type*} [Group G] (g h : G) (ξ : GroupHilbert G) :
    rightRegular g ξ h = ξ (h * g) := by
  simp [rightRegular, hilbertPermutation_apply]

theorem leftRegular_delta {G : Type*} [Group G] (g h : G) :
    leftRegular g (groupDelta h) = groupDelta (g * h) :=
  hilbertPermutation_delta (Equiv.mulLeft g) h

theorem rightRegular_delta {G : Type*} [Group G] (g h : G) :
    rightRegular g (groupDelta h) = groupDelta (h * g⁻¹) :=
  hilbertPermutation_delta (Equiv.mulRight g⁻¹) h

theorem leftRegular_mul {G : Type*} [Group G] (g h : G) (ξ : GroupHilbert G) :
    leftRegular (g * h) ξ = leftRegular g (leftRegular h ξ) :=
  lp.ext (funext (fun k => by simp [leftRegular_apply, mul_assoc]))

theorem rightRegular_mul {G : Type*} [Group G] (g h : G) (ξ : GroupHilbert G) :
    rightRegular (g * h) ξ = rightRegular g (rightRegular h ξ) :=
  lp.ext (funext (fun k => by simp [rightRegular_apply, mul_assoc]))

theorem leftRegular_one {G : Type*} [Group G] (ξ : GroupHilbert G) :
    leftRegular (1 : G) ξ = ξ :=
  lp.ext (funext (fun k => by simp [leftRegular_apply]))

theorem rightRegular_one {G : Type*} [Group G] (ξ : GroupHilbert G) :
    rightRegular (1 : G) ξ = ξ :=
  lp.ext (funext (fun k => by simp [rightRegular_apply]))

theorem regular_commute {G : Type*} [Group G] (g h : G) (ξ : GroupHilbert G) :
    leftRegular g (rightRegular h ξ) = rightRegular h (leftRegular g ξ) :=
  lp.ext (funext (fun k => by simp [leftRegular_apply, rightRegular_apply, mul_assoc]))

noncomputable def leftRegularOperator {G : Type*} [Group G] (g : G) :
    GroupHilbert G →L[ℂ] GroupHilbert G :=
  (leftRegular g).toLinearIsometry.toContinuousLinearMap

noncomputable def rightRegularOperator {G : Type*} [Group G] (g : G) :
    GroupHilbert G →L[ℂ] GroupHilbert G :=
  (rightRegular g).toLinearIsometry.toContinuousLinearMap

theorem regularOperator_commute {G : Type*} [Group G] (g h : G) :
    (leftRegularOperator g).comp (rightRegularOperator h) =
      (rightRegularOperator h).comp (leftRegularOperator g) :=
  ContinuousLinearMap.ext (regular_commute g h)

end Complementation
