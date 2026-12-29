import Microstates.RelativeUnitary

namespace Microstates.DoubleComm
open MatrixTuple MatrixSize RelativeUnitary
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {n N : ℕ}

def one (X : Mat N) (hx : star X = X) : Space 1 N →L[ℝ] Space 1 N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => ofMatrices (fun _ => comm X (comm X (matrix y 0))) (by
        intro i
        change star (comm X (comm X (matrix y 0))) = _
        have he : star (matrix y 0) = matrix y 0 := (hermitian y 0).eq
        simp only [RelativeUnitary.comm,star_sub,star_mul,hx,he]
        noncomm_ring)
      map_add' := by
        intro u v
        apply MatrixTuple.ext
        intro i
        simp only [matrix_add,matrix_ofMatrices,RelativeUnitary.comm,mul_add,add_mul]
        noncomm_ring
      map_smul' := by
        intro a u
        apply MatrixTuple.ext
        intro i
        simp only [RingHom.id_apply,matrix_smul,matrix_ofMatrices,RelativeUnitary.comm,
          mul_smul_comm,smul_mul_assoc,← smul_sub] }

def lap (x : Space n N) := ∑ i, one (matrix x i) (hermitian x i).eq

def regular (x : Space n N) (r : ℝ) : Space 1 N →L[ℝ] Space 1 N :=
  r • ContinuousLinearMap.id ℝ _ + lap x

theorem estimate (x : Space n N) {B D : ℝ} (hb : 0 ≤ B)
    (hx : ∀ i, ‖matrix x i‖ ≤ B) (y : Space 1 N)
    (hy : ∀ i, size (comm (matrix x i) (matrix y 0)) ≤ D) :
    ‖lap x y‖ ≤ n * (2*B*D) := by
  rw [lap,ContinuousLinearMap.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin n, 2*B*D := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← MatrixSize.single]
      change size (comm (matrix x i) (comm (matrix x i) (matrix y 0))) ≤ _
      exact (comm_norm _ _).trans (mul_le_mul (by gcongr; exact hx i) (hy i)
        (nonneg _) (by positivity))
    _ = _ := by simp

theorem op_bound (x : Space n N) {B r : ℝ} (hb : 0 ≤ B)
    (hx : ∀ i, ‖matrix x i‖ ≤ B) (hr : 0 < r) (hs : r ≤ 1) :
    ‖regular x r‖ ≤ 1 + n * (2*B)^2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  have he := estimate x hb hx y (D := 2*B*‖y‖) (by
    intro i
    refine (comm_norm _ _).trans ?_
    rw [MatrixSize.single]
    gcongr
    exact hx i)
  change ‖r • y + lap x y‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg hr.le]
  linarith only [he,mul_le_mul_of_nonneg_right hs (norm_nonneg y)]

end
end Microstates.DoubleComm
