import Microstates.UnitaryCover

namespace Microstates.OrbitAction
open MatrixTuple MatrixSize RelativeUnitary OrbitRate
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {n N : ℕ}

def act (u : unitary (Mat N)) (x : Space n N) : Space n N :=
  ofMatrices (fun i => (u : Mat N) * matrix x i * star (u : Mat N)) (by
    intro i
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,(hermitian x i).eq,
      Matrix.star_eq_conjTranspose,Matrix.conjTranspose_conjTranspose,← mul_assoc])

theorem action (u : unitary (Mat N)) (x : Space n N) (i) :
    matrix (act u x) i = (u : Mat N) * matrix x i * star (u : Mat N) := rfl

theorem mul (u v : unitary (Mat N)) (x : Space n N) : act u (act v x) = act (u*v) x := by
  apply MatrixTuple.ext
  intro i
  simp only [action,Submonoid.coe_mul,star_mul,mul_assoc]

theorem inverse (u : unitary (Mat N)) (x : Space n N) : act (star u) (act u x) = x := by
  rw [mul,show star u * u = 1 from Subtype.ext u.property.1]
  apply MatrixTuple.ext
  intro i
  simp [action]

theorem iso (u : unitary (Mat N)) (x y : Space n N) :
    dist (act u x) (act u y) = dist x y := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [MatrixTuple.dist_sq,MatrixTuple.dist_sq]
  refine Finset.sum_congr rfl fun i _ => ?_
  let f := Unitary.conjStarAlgAut ℂ (Mat N) u
  change (tr ((f (matrix x i) - f (matrix y i))^2)).re = _
  rw [← map_sub,← map_pow]
  have ht (b : Mat N) : tr (f b) = tr b := by
    rw [tr,tr,show f b = (u : Mat N) * b * star (u : Mat N) from rfl,
      Matrix.trace_mul_comm,← mul_assoc,u.property.1,one_mul]
  rw [ht]

theorem moving (u v : unitary (Mat N)) (x : Space n N) {R : ℝ}
    (hx : ∀ i, ‖matrix x i‖ ≤ R) :
    dist (act u x) (act v x) ≤ (n:ℝ) * (2*R) * size ((u : Mat N) - (v : Mat N)) := by
  rw [dist_eq_norm,mul_assoc]
  refine (OrbitDecoder.coord_sum _).trans ?_
  refine le_trans (b := ∑ _ : Fin n, 2*R * size ((u : Mat N) - (v : Mat N))) ?_ (by simp)
  refine Finset.sum_le_sum fun i _ => ?_
  let a := matrix x i
  let d := (u : Mat N) - (v : Mat N)
  have he : matrix (act u x - act v x) i =
      d*a*star (u : Mat N) + (v : Mat N)*(a*star d) := by
    rw [matrix_sub,action,action]
    unfold a d
    rw [star_sub]
    noncomm_ring
  rw [he,two_mul,add_mul]
  refine (MatrixSize.add _ _).trans (add_le_add ?_ ?_)
  · rw [show star (u : Mat N) = ((star u : unitary (Mat N)) : Mat N) from rfl,isometry_right]
    exact (right d a).trans (mul_le_mul_of_nonneg_right (hx i) (nonneg _))
  rw [RelativeUnitary.isometry]
  refine (left a _).trans ?_
  rw [MatrixSize.adjoint]
  exact mul_le_mul_of_nonneg_right (hx i) (nonneg _)

end
end Microstates.OrbitAction
