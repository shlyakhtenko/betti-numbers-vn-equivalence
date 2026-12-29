import Microstates.MatrixTuple
import Mathlib.Analysis.InnerProductSpace.LinearMap

namespace Microstates.MatrixCoefficient
open MatrixTuple
open scoped Matrix.Norms.L2Operator Matrix
noncomputable section
variable {N m : ℕ}
abbrev Vec (N : ℕ) := EuclideanSpace ℂ (Fin N)
def op (a : Mat N) : Vec N →L[ℂ] Vec N := Matrix.toEuclideanCLM (𝕜 := ℂ) a

theorem hs_bound (a : Mat N) (u : Vec N) (hu : ‖u‖ ≤ 1) :
    ‖op a u‖ ^ 2 ≤ ∑ j, ∑ k, ‖a k j‖ ^ 2 := by
  have hv := pow_le_pow_left₀ (norm_nonneg _) hu 2
  rw [PiLp.norm_sq_eq_of_L2,one_pow] at hv
  rw [PiLp.norm_sq_eq_of_L2,Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  change ‖∑ j, a i j * u j‖ ^ 2 ≤ _
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖a i j‖) (fun j => ‖u j‖)).trans ?_
  exact mul_le_of_le_one_right (Finset.sum_nonneg fun _ _ => sq_nonneg _) hv

theorem coord (hN : 0 < N) (x : Space m N) (i : Fin m) :
    (∑ j, ∑ k, ‖matrix x i k j‖ ^ 2) ≤ (N:ℝ) * ‖x‖ ^ 2 := by
  have ht (j : Fin m) := tr_star_mul (matrix x j)
  have he (j : Fin m) : (tr (matrix x j ^ 2)).re =
      (∑ l, ∑ k, ‖matrix x j k l‖ ^ 2) / (N:ℝ) := by
    rw [sq, ← ht j, (hermitian x j).eq]
  rw [mul_comm, ← div_le_iff₀ (by positivity : 0 < (N:ℝ)),MatrixTuple.norm_sq,← he i]
  exact Finset.single_le_sum (f := fun j => (tr (matrix x j ^ 2)).re)
    (fun j _ => by
      dsimp only
      rw [he]
      exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Nat.cast_nonneg _)) (Finset.mem_univ i)

def test (i : Fin m) (u v : Vec N) : StrongDual ℝ (Space m N) :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ)
    { toFun := fun x => (inner ℂ (op (matrix x i) u) v).re
      map_add' := by
        intro x y
        simp [op,map_add,inner_add_left]
      map_smul' := by
        intro r x
        simp only [op,matrix_smul,← Complex.coe_smul r,map_smul,ContinuousLinearMap.smul_apply,inner_smul_left]
        simp }

theorem test_norm (hN : 0 < N) (i : Fin m) {u v : Vec N} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖test i u v‖ ^ 2 ≤ (N:ℝ) := by
  apply (Real.le_sqrt (norm_nonneg (test i u v)) (Nat.cast_nonneg N)).mp
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  change ‖(inner ℂ (op (matrix x i) u) v).re‖ ≤ _
  rw [Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hv).trans ?_))
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg N)]
  exact (hs_bound _ u hu).trans (coord hN x i)

end
end Microstates.MatrixCoefficient
