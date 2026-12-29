import Microstates.OrbitCayley

namespace Microstates.RelativeUnitary
open MatrixTuple MatrixSize
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section
variable {N : ℕ}

theorem isometry (u : unitary (Mat N)) (A : Mat N) :
    size ((u : Mat N)*A) = size A := by
  apply (sq_eq_sq₀ (nonneg _) (nonneg _)).mp
  have ht (B : Mat N) : size B ^ 2 = (tr (star B * B)).re := by
    rw [square,Matrix.star_eq_conjTranspose,tr_star_mul]
    rfl
  rw [ht,ht,star_mul,mul_assoc,← mul_assoc (star (u : Mat N)),u.property.1,one_mul]

theorem isometry_right (u : unitary (Mat N)) (A : Mat N) :
    size (A*(u : Mat N)) = size A := by
  rw [← MatrixSize.adjoint,star_mul]
  exact (isometry (star u) _).trans (MatrixSize.adjoint A)

def field (V : Mat N) : Space 1 N :=
  ofMatrices (fun _ => Complex.I • (V - star V)) (by
    intro i
    change star (Complex.I • (V - star V)) = _
    rw [star_smul,star_sub,star_star]
    rw [show star Complex.I = -Complex.I by simp,neg_smul,← smul_neg,neg_sub])

theorem coord_field (V : Mat N) :
    matrix (field V) 0 = Complex.I • (V - star V) := rfl

theorem field_norm {V : Mat N} (hv : ‖V-1‖ ≤ 1/4) : ‖field V‖ ≤ 1 := by
  rw [← MatrixSize.single,coord_field,MatrixSize.smul,Complex.norm_I,one_mul,
    show V - star V = (V-1) - star (V-1) by rw [star_sub,star_one]; abel]
  refine (MatrixSize.sub _ _).trans ?_
  rw [MatrixSize.adjoint]
  linarith [le_op (V-1)]

theorem field_dist (V W : Mat N) :
    dist (field V) (field W) = size ((V-W) - star (V-W)) := by
  rw [← MatrixSize.distance,coord_field,coord_field,← smul_sub,MatrixSize.smul,
    Complex.norm_I,one_mul,star_sub]
  congr 1
  abel

theorem defect {V : Mat N} (hu : star V * V = 1) :
    star (V-1) * (V-1) = 1+1-(V+star V) := by
  rw [star_sub,star_one,sub_mul,mul_sub,hu,mul_one,one_mul]
  abel

theorem real_part {V W : Mat N} (hu : star V * V = 1) (hw : star W * W = 1)
    (hv : ‖V-1‖ ≤ 1/4) (hz : ‖W-1‖ ≤ 1/4) :
    size ((V-W)+star (V-W)) ≤ 1/2 * size (V-W) := by
  have he : (V-W)+star (V-W) = -(star (V-1)*(V-W) + star (V-W)*(W-1)) := by
    have hd : star (V-1)*(V-W) + star (V-W)*(W-1) =
        star (V-1)*(V-1) - star (W-1)*(W-1) := by
      rw [star_sub,star_sub,star_sub]
      noncomm_ring
    rw [hd,defect hu,defect hw,star_sub]
    abel
  rw [he,MatrixSize.neg]
  refine (MatrixSize.add _ _).trans ?_
  have hl := MatrixSize.left (star (V-1)) (V-W)
  have hr := MatrixSize.right (star (V-W)) (W-1)
  rw [norm_star] at hl
  rw [MatrixSize.adjoint] at hr
  linarith only [hl,hr,mul_le_mul_of_nonneg_right hv (nonneg (V-W)),
    mul_le_mul_of_nonneg_right hz (nonneg (V-W))]


theorem lower {V W : Mat N} (hu : star V * V = 1) (hw : star W * W = 1)
    (hv : ‖V-1‖ ≤ 1/4) (hz : ‖W-1‖ ≤ 1/4) :
    size (V-W) ≤ dist (field V) (field W) := by
  rw [field_dist]
  have h := MatrixSize.add ((V-W) - star (V-W)) ((V-W) + star (V-W))
  rw [show (V-W) - star (V-W) + ((V-W) + star (V-W)) = (V-W)+(V-W) by abel,
    OrbitCayley.twice] at h
  linarith only [h,real_part hu hw hv hz,nonneg (V-W)]

def comm (X V : Mat N) := X * V - V * X

theorem comm_field {X : Mat N} (hx : star X = X) (V : Mat N) :
    size (comm X (matrix (field V) 0)) ≤ 2 * size (comm X V) := by
  have he : comm X (matrix (field V) 0) = Complex.I • (comm X V + star (comm X V)) := by
    rw [coord_field,comm,comm,mul_smul_comm,smul_mul_assoc,star_sub,star_mul,star_mul,hx,
      mul_sub,sub_mul,← smul_sub]
    congr 1
    abel
  rw [he,MatrixSize.smul,Complex.norm_I,one_mul,two_mul]
  simpa only [MatrixSize.adjoint] using MatrixSize.add (comm X V) (star (comm X V))

theorem comm_norm (X V : Mat N) : size (comm X V) ≤ 2 * ‖X‖ * size V := by
  rw [comm,two_mul,add_mul]
  exact (MatrixSize.sub _ _).trans (add_le_add (MatrixSize.left _ _) (MatrixSize.right _ _))

end
end Microstates.RelativeUnitary
