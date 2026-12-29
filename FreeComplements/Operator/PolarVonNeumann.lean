import FreeComplements.Operator.PolarEquivariance
import CStarAbsorption.VonNeumannStarOrder

/-! # F03: concrete polar decomposition inside a von Neumann algebra -/

namespace FreeComplements
open CStarAbsorption
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem polarOperator_mem (V : VonNeumannAlgebra H) (T : H →L[ℂ] H) (hT : T ∈ V) :
    polarOperator T ∈ V := by
  change polarOperator T ∈ (V : Set (H →L[ℂ] H))
  rw [← V.centralizer_centralizer]
  intro b hb
  exact (polarOperator_commute T b (hb T hT)
    (hb T.adjoint (star_mem hT))).symm.eq

theorem operatorModulus_mem (V : VonNeumannAlgebra H) (T : H →L[ℂ] H) (hT : T ∈ V) :
    operatorModulus T ∈ V :=
  vonNeumann_sqrt_mem V (T.adjoint * T) (mul_mem (star_mem hT) hT) (star_mul_self_nonneg T)

theorem vonNeumann_polar_decomposition (V : VonNeumannAlgebra H)
    (T : H →L[ℂ] H) (hT : T ∈ V) :
    ∃ v : H →L[ℂ] H, v ∈ V ∧ ‖v‖ ≤ 1 ∧ T = v * CFC.sqrt (T.adjoint * T) ∧
      v.adjoint * v = T.kerᗮ.starProjection ∧
      v * v.adjoint = T.range.topologicalClosure.starProjection := by
  exact ⟨polarOperator T, polarOperator_mem V T hT, polarOperator_norm_le T,
    (polarOperator_modulus T).symm, polarOperator_initial_ker T, polarOperator_final T⟩

end FreeComplements
