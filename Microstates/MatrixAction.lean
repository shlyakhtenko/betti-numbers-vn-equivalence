import Microstates.MatrixTuple
import Mathlib.LinearAlgebra.Trace

namespace Microstates.MatrixAction

open MatrixTuple
noncomputable section
variable {N : ℕ}

noncomputable def action (a b : Mat N) : Module.End ℂ (Mat N) :=
  (LinearMap.mulRight ℂ b).comp (LinearMap.mulLeft ℂ a)

theorem entry (x : Mat N) (i j : Fin N) :
    (Matrix.stdBasis ℂ (Fin N) (Fin N)).repr x (i,j) = x i j := by
  simp [Matrix.stdBasis]

theorem trace (a b : Mat N) :
    LinearMap.trace ℂ (Mat N) (action a b) = Matrix.trace a * Matrix.trace b := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Matrix.stdBasis ℂ (Fin N) (Fin N))]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type,
    LinearMap.toMatrix_apply, entry, Matrix.stdBasis_eq_single]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change (a * Matrix.single i j (1 : ℂ) * b) i j = _
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · simp [Matrix.mul_single_apply_same]
  · intro k _ hk
    rw [Matrix.mul_single_apply_of_ne (1 : ℂ) i j i k hk a, zero_mul]
  · simp

theorem normalized (a b : Mat N) :
    LinearMap.trace ℂ (Mat N) (action a b) / (N : ℂ) ^ 2 = tr a * tr b := by
  rw [trace, tr, tr, div_mul_div_comm, sq]

end
end Microstates.MatrixAction
