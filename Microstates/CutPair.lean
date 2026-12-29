import Microstates.DensityPair
import Microstates.RightCommutant

namespace Microstates.CutPair
open Complementation Blocks MatrixTrace CutColumn RowDensity
open scoped ComplexOrder InnerProductSpace
noncomputable section
variable {F G N : Type*} [Group G] [Fintype F] [DecidableEq F]
  [CStarAlgebra N] [PartialOrder N] [StarOrderedRing N]
  (φ : N →ₚ[ℂ] ℂ) (f : (groupVonNeumannAlgebra G).toStarSubalgebra →⋆ₐ[ℂ] N)
  {Q : Matrix F F N}
  (hQ : IsStarProjection Q) (central : ∀ i j a, φ (Q i j * a) = φ (a * Q i j))
  (rest : ∀ a, φ (f a) = groupVectorFunctional a.val)

theorem inv (g : G) : star (unit g) = unit g⁻¹ := by
  apply Subtype.ext
  change star (leftRegularOperator g) = _
  rw [ContinuousLinearMap.star_eq_adjoint, leftRegularOperator_adjoint]
  rfl

theorem mul (g h : G) : unit g * unit h = unit (g * h) :=
  Subtype.ext (leftRegularOperator_mul g h).symm

include hQ central rest

theorem entry (i j : F) (g h : G) :
    block (AntiGram.X (V φ f Q)) i j (groupDelta g) h =
    φ (Q i j * f (unit (g * h⁻¹))) := by
  have e := DensityPair.pair φ f hQ central rest i j (unit g) (unit h)
  rw [at_unit, at_unit, groupDelta_inner, mul_assoc, ← map_star, inv, ← map_mul, mul] at e
  exact e

theorem member : InAlgebra (AntiGram.X (V φ f Q)) := by
  intro i j
  apply RightCommutant.mem_iff_delta.mpr
  intro g
  apply lp.ext
  funext h
  rw [rightRegular_apply, entry φ f hQ central rest, entry φ f hQ central rest,
    mul_inv_rev, inv_inv, one_mul]

theorem density (i j : F) (a : (groupVonNeumannAlgebra G).toStarSubalgebra) :
    groupVectorFunctional (block (AntiGram.X (V φ f Q)) i j * a.val) =
      φ (Q i j * f a) := by
  have e := DensityPair.pair φ f hQ central rest i j a (unit 1)
  have one : unit (1 : G) = 1 := Subtype.ext leftRegularOperator_one
  rw [at_unit, one, map_one, star_one, mul_one] at e
  exact e

end
end Microstates.CutPair
