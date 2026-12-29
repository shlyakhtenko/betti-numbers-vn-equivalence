import Microstates.NearPolar
import Microstates.MatrixSize

namespace Microstates.PolarControl
open MatrixTuple MatrixSize
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {N : ℕ}

theorem anti (s d e : Mat N) (hs : ‖s-1‖ ≤ 3/4)
    (h : s*d+d*s = e+star e) : size d ≤ 4*size e := by
  have he : (2 : ℂ) • d = e+star e - ((s-1)*d + d*(s-1)) := by
    rw [← h,two_smul,sub_mul,mul_sub,one_mul,mul_one]
    abel
  have hh := (MatrixSize.sub (e+star e) ((s-1)*d+d*(s-1))).trans
    (add_le_add (MatrixSize.add _ _) ((MatrixSize.add _ _).trans
      (add_le_add (MatrixSize.left _ _) (MatrixSize.right _ _))))
  rw [← he,MatrixSize.smul,MatrixSize.adjoint] at hh
  norm_num at hh
  linarith [mul_le_mul_of_nonneg_right hs (MatrixSize.nonneg d)]

noncomputable local instance matCStar (n : ℕ) : CStarAlgebra (Mat n) where

theorem replace [NeZero N] (w : Mat N) (h : ‖w-1‖ ≤ 1/4) :
    ∃ u : unitary (Mat N), ∀ x y : Mat N, star x = x → star y = y →
      size (x - star u.val*y*u.val) ≤ 4*size (w*x-y*w) := by
  obtain ⟨u,s,hs,hn,rfl⟩ := NearPolar.factor w h
  refine ⟨u,fun x y hx hy => ?_⟩
  let z := star u.val*y*u.val
  have hz : star z = z := by unfold z; rw [star_mul,star_mul,star_star,hy,← mul_assoc]
  have he : s*x-z*s = star u.val*(u.val*s*x-y*(u.val*s)) := by
    unfold z
    rw [mul_sub,← mul_assoc,← mul_assoc,u.property.1,one_mul]
    simp only [mul_assoc]
  have h₁ : s*(x-z)+(x-z)*s = (s*x-z*s)+star (s*x-z*s) := by
    rw [star_sub,star_mul,star_mul,hs,hx,hz]
    noncomm_ring
  refine (anti s _ _ hn h₁).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [he]
  refine (MatrixSize.left _ _).trans ?_
  rw [norm_star,CStarRing.norm_coe_unitary,one_mul]

end Microstates.PolarControl
