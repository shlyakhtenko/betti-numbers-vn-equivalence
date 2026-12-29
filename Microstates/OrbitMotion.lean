import Microstates.RelativeUnitary
import Microstates.OrbitRate

namespace Microstates.OrbitMotion
open MatrixTuple OrbitGaussian GUE OrbitCayley MatrixSize RelativeUnitary
open scoped Matrix Matrix.Norms.L2Operator GaussianPacking
noncomputable section
variable {N n : ℕ}

def unit (ω : Sample N) := U (H N ω)

def V (η ω : Sample N) : Mat N := star (unit η : Mat N) * (unit ω : Mat N)

def Z (x : Space n N) (ω : Sample N) : Space n N :=
  ofMatrices (fun i => (unit ω : Mat N) * matrix x i * star (unit ω : Mat N)) (by
    intro i
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,(hermitian x i).eq,
      Matrix.star_eq_conjTranspose,Matrix.conjTranspose_conjTranspose,← mul_assoc])

theorem conjugate (x : Space n N) (ω : Sample N) : OrbitRate.Conjugate x (Z x ω) :=
  ⟨unit ω,fun _ => rfl⟩

theorem close {η ω : Sample N} (hη : η ∈ good N) (hω : ω ∈ good N) :
    ‖V η ω - 1‖ ≤ 1/4 := by
  have he : V η ω - 1 = star (unit η : Mat N) * ((unit ω : Mat N) - (unit η : Mat N)) := by
    rw [V,mul_sub,(unit η).property.1]
  rw [he,show star (unit η : Mat N) = ((star (unit η) : unitary (Mat N)) : Mat N) from rfl,
    CStarRing.norm_coe_unitary_mul]
  have h := norm_sub_le ((unit ω : Mat N) - 1) ((unit η : Mat N) - 1)
  rw [sub_sub_sub_cancel_right] at h
  exact h.trans (by
    unfold unit
    linarith [near (x := H N ω) hω,near (x := H N η) hη])

theorem un (η ω : Sample N) : star (V η ω) * V η ω = 1 := by
  rw [V,star_mul,star_star,mul_assoc,← mul_assoc (unit η : Mat N),
    (unit η).property.2,one_mul,(unit ω).property.1]

theorem inverse {η ω ξ : Sample N} (hη : η ∈ good N) (hω : ω ∈ good N) (hξ : ξ ∈ good N) :
    dist (H N ω) (H N ξ) ≤ 512 * dist (field (V η ω)) (field (V η ξ)) := by
  have he := lower (un η ω) (un η ξ) (close hη hω) (close hη hξ)
  rw [V,V,← mul_sub] at he
  rw [show star (unit η : Mat N) = ((star (unit η) : unitary (Mat N)) : Mat N) from rfl,
    RelativeUnitary.isometry] at he
  exact (inverse_bound (x := H N ω) (y := H N ξ) hω hξ).trans
    (mul_le_mul_of_nonneg_left he (by norm_num))

theorem difference (x : Space n N) (η ω : Sample N) (i : Fin n) :
    size (comm (matrix x i) (V η ω)) ≤ dist (Z x η) (Z x ω) := by
  have he : comm (matrix x i) (V η ω) = star (unit η : Mat N) *
      (matrix (Z x η) i - matrix (Z x ω) i) * (unit ω : Mat N) := by
    rw [Z,Z,matrix_ofMatrices,matrix_ofMatrices,mul_sub,sub_mul,RelativeUnitary.comm,V]
    simp only [← mul_assoc,(unit η).property.1,one_mul]
    simp only [mul_assoc,(unit ω).property.1,mul_one]
  rw [he,isometry_right,show star (unit η : Mat N) =
    ((star (unit η) : unitary (Mat N)) : Mat N) from rfl,
    RelativeUnitary.isometry,← matrix_sub,dist_eq_norm]
  exact MatrixSize.coord _ _

end
end Microstates.OrbitMotion
