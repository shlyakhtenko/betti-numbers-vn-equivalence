import Microstates.ColumnRepair
import Microstates.OrbitCover

namespace Microstates.BlockRepair
open MatrixTuple MatrixSize RelativeUnitary BlockColumn OrbitAction
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section
variable {M N n : ℕ} {p : Mat M}

def patch (p x a : Mat M) := x + (1-p)*a*(1-p)

theorem herm (hp : IsStarProjection p) (x a : Mat M) (hx : star x = x) (ha : star a = a) :
    star (patch p x a) = patch p x a := by
  rw [patch,star_add,star_mul,star_mul,hx,ha,star_sub,star_one,hp.2,mul_assoc]

theorem bound [NeZero M] (hp : IsStarProjection p) (x a : Mat M)
    (hx : star x = x) (ha : star a = a) (hs : p*x = x) :
    size (patch p x a - a) ≤ 3*size (a*p-x) := by
  have hn : ‖p‖ ≤ 1 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self p
    rw [← Matrix.star_eq_conjTranspose,hp.2,hp.1] at h
    nlinarith
  have hq : ‖1-p‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have e : a - patch p x a = star (a*p-x) + (1-p)*(a*p-x) := by
    rw [patch,star_sub,star_mul,hp.2,ha,hx]
    simp only [mul_sub,sub_mul,one_mul,mul_one,hs,mul_assoc]
    abel
  rw [← MatrixSize.neg,neg_sub,e]
  refine (MatrixSize.add _ _).trans ?_
  rw [MatrixSize.adjoint]
  have h := (MatrixSize.left (1-p) (a*p-x)).trans
    (mul_le_mul_of_nonneg_right hq (MatrixSize.nonneg _))
  linarith

theorem move (u : unitary (Mat M)) (z x y : Mat M) (hs : p*x = x) :
    size (star u.val*y*u.val*p-x) ≤ size (y*z-z*x) +
      (‖y‖+‖x‖)*size (z-u.val*p) := by
  rw [← isometry u, mul_sub,← mul_assoc,← mul_assoc,← mul_assoc,u.property.2,one_mul]
  have e : y*u.val*p-u.val*x =
      (y*z-z*x) - y*(z-u.val*p) + (z-u.val*p)*x := by
    simp only [mul_sub,sub_mul,mul_assoc,hs]
    abel
  rw [e]
  refine (MatrixSize.add _ _).trans ?_
  have h := MatrixSize.sub (y*z-z*x) (y*(z-u.val*p))
  linarith [MatrixSize.left y (z-u.val*p), MatrixSize.right (z-u.val*p) x]

end
end Microstates.BlockRepair
