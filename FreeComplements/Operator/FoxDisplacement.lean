import FreeComplements.Group.FoxEvaluation
import FreeComplements.Operator.CoefficientControl
import Mathlib.Analysis.InnerProductSpace.PiL2
namespace FreeComplements
open Complementation
variable {I : Type*} [DecidableEq I] [Fintype I]

/-- The Fox fundamental identity evaluated in the concrete regular representation. -/
theorem fox_fundamental_operator (g : FreeGroup I) :
    ∑ j, groupRingRegular (foxDerivative j g) * (leftRegularOperator (FreeGroup.of j) - 1) =
      leftRegularOperator g - 1 := by
  simpa only [map_sum, map_mul, map_sub, map_one, groupRingRegular_of] using
    congrArg groupRingRegular (fox_fundamental g)

/-- The Fox row on a single coordinate is the corresponding evaluated derivative. -/
theorem foxRow_single (g : FreeGroup I) (i : I) (v : GroupHilbert (FreeGroup I)) :
    foxRow g (PiLp.single 2 i v) = groupRingRegular (foxDerivative i g) v := by
  simp [foxRow, ContinuousLinearMap.sum_apply, PiLp.proj, PiLp.single_apply, apply_ite, map_zero]
/-- Coordinates of the actual Hilbert adjoint of the Fox row. -/
theorem foxRow_adjoint_apply (g : FreeGroup I) (ξ : GroupHilbert (FreeGroup I)) (i : I) :
    ((foxRow g).adjoint ξ) i = (groupRingRegular (foxDerivative i g)).adjoint ξ := by
  apply ext_inner_left ℂ
  intro v
  have he := (foxRow g).adjoint_inner_right (PiLp.single 2 i v) ξ
  rw [foxRow_single, PiLp.inner_apply, Finset.sum_eq_single i] at he
  · simp only [PiLp.single_apply, ↓reduceIte] at he
    exact he.trans ((groupRingRegular (foxDerivative i g)).adjoint_inner_right v ξ).symm
  · intro b hb hbi
    simp [hbi]
  · simp
/-- The squared norm of the Fox-row adjoint is the sum of squared coordinate norms. -/
theorem foxRow_adjoint_norm_sq (g : FreeGroup I) (ξ : GroupHilbert (FreeGroup I)) :
    ‖(foxRow g).adjoint ξ‖ ^ 2 =
      ∑ i, ‖(groupRingRegular (foxDerivative i g)).adjoint ξ‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [foxRow_adjoint_apply]

/-- Finite Cauchy–Schwarz for the actual Fox-row adjoint coordinates. -/
theorem foxRow_adjoint_sum_norm_le (g : FreeGroup I) (ξ : GroupHilbert (FreeGroup I)) :
    (∑ i, ‖(groupRingRegular (foxDerivative i g)).adjoint ξ‖) ≤
      Real.sqrt (Fintype.card I) * ‖(foxRow g).adjoint ξ‖ := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : I => (1 : ℝ))
    (fun i => ‖(groupRingRegular (foxDerivative i g)).adjoint ξ‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ← foxRow_adjoint_norm_sq, Real.sqrt_sq (norm_nonneg _)] at h
  exact h
/-- Adjoint of the evaluated Fox fundamental identity, with reversed product order. -/
theorem fox_fundamental_operator_adjoint (g : FreeGroup I) :
    ∑ j, (leftRegularOperator (FreeGroup.of j)⁻¹ - 1) *
      (groupRingRegular (foxDerivative j g)).adjoint = leftRegularOperator g⁻¹ - 1 := by
  simpa only [star_sum, star_mul, star_sub, star_one, ContinuousLinearMap.star_eq_adjoint,
    leftRegularOperator_adjoint] using congrArg star (fox_fundamental_operator g)

omit [DecidableEq I] [Fintype I] in
/-- A regular translation minus the identity has vector bound two. -/
theorem regular_sub_one_apply_norm_le {G : Type*} [Group G] (g : G) (ξ : GroupHilbert G) :
    ‖(leftRegularOperator g - 1) ξ‖ ≤ 2 * ‖ξ‖ := by
  have h := norm_sub_le (leftRegular g ξ) ξ
  rw [(leftRegular g).norm_map] at h
  exact h.trans_eq (by ring)
/-- The fundamental displacement estimate for an arbitrary finite generator type. -/
theorem fox_fundamental_displacement_le (g : FreeGroup I)
    (ξ : GroupHilbert (FreeGroup I)) :
    ‖(leftRegularOperator g - 1) ξ‖ ≤
      2 * Real.sqrt (Fintype.card I) * ‖(foxRow g).adjoint ξ‖ := by
  calc
    _ = ‖(leftRegularOperator g⁻¹ - 1) ξ‖ := (regular_inverse_displacement g ξ).symm
    _ = ‖∑ j, (leftRegularOperator (FreeGroup.of j)⁻¹ - 1)
        ((groupRingRegular (foxDerivative j g)).adjoint ξ)‖ := by
      rw [← fox_fundamental_operator_adjoint, ContinuousLinearMap.sum_apply]
      rfl
    _ ≤ ∑ j, ‖(leftRegularOperator (FreeGroup.of j)⁻¹ - 1)
        ((groupRingRegular (foxDerivative j g)).adjoint ξ)‖ := norm_sum_le _ _
    _ ≤ ∑ j, 2 * ‖(groupRingRegular (foxDerivative j g)).adjoint ξ‖ :=
      Finset.sum_le_sum fun j _ => regular_sub_one_apply_norm_le _ _
    _ = 2 * ∑ j, ‖(groupRingRegular (foxDerivative j g)).adjoint ξ‖ :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * (Real.sqrt (Fintype.card I) * ‖(foxRow g).adjoint ξ‖) :=
      mul_le_mul_of_nonneg_left (foxRow_adjoint_sum_norm_le g ξ) (by norm_num)
    _ = _ := by ring
omit [DecidableEq I] [Fintype I] in
/-- Blueprint G07.1 for the rank-n free group and the actual Fox-row adjoint. -/
theorem freeGroup_fox_displacement_le {n : ℕ} (g : FreeGroup (Fin n))
    (ξ : GroupHilbert (FreeGroup (Fin n))) :
    ‖(leftRegularOperator g - 1) ξ‖ ≤ 2 * Real.sqrt n * ‖(foxRow g).adjoint ξ‖ := by
  simpa only [Fintype.card_fin] using fox_fundamental_displacement_le g ξ
end FreeComplements
