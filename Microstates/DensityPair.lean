import Microstates.RowDensity

namespace Microstates.DensityPair
open Complementation Blocks MatrixTrace CutColumn RowDensity
open scoped ComplexOrder InnerProductSpace
noncomputable section
variable {F G N : Type*} [Group G] [Fintype F] [DecidableEq F]
  [CStarAlgebra N] [PartialOrder N] [StarOrderedRing N]
  (φ : N →ₚ[ℂ] ℂ) (f : (groupVonNeumannAlgebra G).toStarSubalgebra →⋆ₐ[ℂ] N)
  {Q : Matrix F F N}
local notation "H" => PiLp 2 (fun _ : F => GroupHilbert G)

omit [Fintype F] in
theorem single (i : F) (a : (groupVonNeumannAlgebra G).toStarSubalgebra) :
    J (Pi.single (M := fun _ : F => (groupVonNeumannAlgebra G).toStarSubalgebra) i a) = PiLp.single 2 i (atOne a) := by
  apply PiLp.ext
  intro k
  change atOne ((Pi.single (M := fun _ : F => (groupVonNeumannAlgebra G).toStarSubalgebra) i a) k) = _
  by_cases h : k = i
  · subst k; simp
  · rw [Pi.single_eq_of_ne h, map_zero, PiLp.single_eq_of_ne _ h]

variable (hQ : IsStarProjection Q) (central : ∀ i j a, φ (Q i j * a) = φ (a * Q i j))
  (rest : ∀ a, φ (f a) = groupVectorFunctional a.val)

set_option maxHeartbeats 900000 in
include hQ central rest in
theorem pair (i j : F) (a b : (groupVonNeumannAlgebra G).toStarSubalgebra) :
    ⟪atOne b, block (AntiGram.X (V φ f Q)) i j (atOne a)⟫_ℂ =
      φ (Q i j * f a * star (f b)) := by
  let X := AntiGram.X (V φ f Q)
  have hs : ContinuousLinearMap.adjoint X = X := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact (AntiGram.nonneg (V φ f Q)).isSelfAdjoint.star_eq
  unfold X at hs
  rw [block, ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
    adjoint_proj_apply, ContinuousLinearMap.comp_apply, adjoint_proj_apply,
    ← single i b, ← single j a, ← ContinuousLinearMap.adjoint_inner_left, hs,
    AntiGram.pair, extend φ f hQ central rest, extend φ f hQ central rest,
    CutRows.inner φ hQ central, Fintype.sum_eq_single i]
  · have e : CutRows.row Q (fun k => f (Pi.single (M := fun _ : F => (groupVonNeumannAlgebra G).toStarSubalgebra) j a k)) i = star (f a) * Q j i := by
      rw [CutRows.row, Fintype.sum_eq_single j, Pi.single_eq_same]
      intro k hk
      rw [Pi.single_eq_of_ne hk, map_zero, star_zero, zero_mul]
    have adj : star (Q j i) = Q i j :=
      congrArg (fun A : Matrix F F N => A i j) hQ.isSelfAdjoint.star_eq
    rw [e, star_mul, adj, star_star, Pi.single_eq_same]
  · intro k hk
    rw [Pi.single_eq_of_ne hk, map_zero, star_zero, mul_zero, map_zero]

end
end Microstates.DensityPair
