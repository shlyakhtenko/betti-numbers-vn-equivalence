import Microstates.HilbertSchmidt

namespace Microstates.MatrixSize
open MatrixTuple HilbertSchmidt
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section
variable {N n : ℕ}

def size (A : Mat N) := hs (fun _ : Fin 1 => A)

theorem nonneg (A : Mat N) : 0 ≤ size A := hs_nonneg _

theorem square (A : Mat N) : size A ^ 2 = energy A / N := by
  simp [size,hs_sq]

theorem le_op (A : Mat N) : size A ≤ ‖A‖ := by
  apply (sq_le_sq₀ (nonneg A) (norm_nonneg A)).mp
  rw [square]
  simpa only [tr_star_mul,energy] using tr_star_mul_le A

theorem add (A B : Mat N) : size (A+B) ≤ size A + size B :=
  hs_add (fun _ : Fin 1 => A) (fun _ => B)

theorem smul (z : ℂ) (A : Mat N) : size (z • A) = ‖z‖ * size A := by
  apply (sq_eq_sq₀ (nonneg _) (mul_nonneg (norm_nonneg _) (nonneg _))).mp
  rw [mul_pow,square,square,energy_smul,mul_div_assoc]

theorem neg (A : Mat N) : size (-A) = size A := by
  simpa using smul (-1) A

theorem sub (A B : Mat N) : size (A-B) ≤ size A + size B := by
  simpa only [sub_eq_add_neg,neg] using add A (-B)

theorem adjoint (A : Mat N) : size (star A) = size A := by
  apply (sq_eq_sq₀ (nonneg _) (nonneg _)).mp
  rw [square,square,Matrix.star_eq_conjTranspose,energy_star]

theorem left (A B : Mat N) : size (A*B) ≤ ‖A‖ * size B := by
  apply (sq_le_sq₀ (nonneg _) (mul_nonneg (norm_nonneg _) (nonneg _))).mp
  rw [mul_pow,square,square,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (energy_left A B) (Nat.cast_nonneg _)

theorem right (A B : Mat N) : size (A*B) ≤ ‖B‖ * size A := by
  apply (sq_le_sq₀ (nonneg _) (mul_nonneg (norm_nonneg _) (nonneg _))).mp
  rw [mul_pow,square,square,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (energy_right A B) (Nat.cast_nonneg _)

theorem coord (x : Space n N) (i : Fin n) : size (matrix x i) ≤ ‖x‖ := by
  apply (sq_le_sq₀ (nonneg _) (norm_nonneg _)).mp
  rw [square,← hs_incl,hs_sq]
  exact div_le_div_of_nonneg_right (Finset.single_le_sum
    (f := fun j => energy (matrix x j)) (fun _ _ => energy_nonneg _) (Finset.mem_univ i))
    (Nat.cast_nonneg _)

theorem single (x : Space 1 N) : size (matrix x 0) = ‖x‖ := by
  apply (sq_eq_sq₀ (nonneg _) (norm_nonneg _)).mp
  rw [square,← hs_incl,hs_sq,Fin.sum_univ_one]
  rfl

theorem distance (x y : Space 1 N) : size (matrix x 0 - matrix y 0) = dist x y := by
  rw [← matrix_sub,single,dist_eq_norm]

end
end Microstates.MatrixSize
