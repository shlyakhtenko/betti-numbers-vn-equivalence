import Microstates.BlockPin

namespace Microstates.RectangularDefect
open MatrixTuple MatrixSize BlockColumn BlockPin
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section
variable {M N : ℕ} (f : Fin N ↪ Fin M)

def defect (w : Matrix (Fin M) (Fin N) ℂ) := Real.sqrt (tr (wᴴ*w)).re

theorem square (w : Matrix (Fin M) (Fin N) ℂ) :
    size (w*(col f)ᴴ)^2 = (Matrix.trace (wᴴ*w)).re / M := by
  have he (a : Mat M) : size a ^ 2 = (tr (aᴴ*a)).re := by
    rw [MatrixSize.square,tr_star_mul]
    rfl
  rw [he,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,tr,
    Matrix.mul_assoc,Matrix.trace_mul_comm (col f),Matrix.mul_assoc wᴴ,
    Matrix.mul_assoc w,BlockPin.iso,Matrix.mul_one,Complex.div_natCast_re]

theorem bound [NeZero N] (w : Matrix (Fin M) (Fin N) ℂ) :
    size (w*(col f)ᴴ) ≤ defect w := by
  have hm : N ≤ M := by simpa using Fintype.card_le_of_injective f f.injective
  have hp : 0 < (M:ℝ) := by exact_mod_cast (NeZero.pos N).trans_le hm
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have h : 0 ≤ (Matrix.trace (wᴴ*w)).re :=
    by
      have hh := sq_nonneg (size (w*(col f)ᴴ))
      rw [square,le_div_iff₀ hp,zero_mul] at hh
      exact hh
  rw [defect,tr,Complex.div_natCast_re]
  apply Real.le_sqrt_of_sq_le
  rw [square]
  exact div_le_div_of_nonneg_left h hn (by exact_mod_cast hm)

def pad (w : Matrix (Fin M) (Fin N) ℂ) : Mat M := w*(col f)ᴴ

theorem support (w : Matrix (Fin M) (Fin N) ℂ) : pad f w * pin f 1 = pad f w := by
  rw [pad,pin,Matrix.mul_one,← Matrix.mul_assoc,Matrix.mul_assoc w,BlockPin.iso,Matrix.mul_one]

theorem gram [NeZero N] (w : Matrix (Fin M) (Fin N) ℂ) :
    size (star (pad f w)*pad f w - pin f 1) ≤ size (wᴴ*w-1) := by
  have h : star (pad f w)*pad f w - pin f 1 = col f * (wᴴ*w-1) * (col f)ᴴ := by
    rw [pad,pin,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,Matrix.mul_sub,Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
  rw [h]
  refine (bound f _).trans ?_
  let a := wᴴ*w - 1
  have he : defect (col f * a) = size a := by
    rw [defect,Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (col f)ᴴ,
      BlockPin.iso,Matrix.one_mul,tr_star_mul]
    exact (congrArg Real.sqrt (MatrixSize.square a).symm).trans (Real.sqrt_sq (MatrixSize.nonneg _))
  exact he.le

theorem intertwine [NeZero N] (w : Matrix (Fin M) (Fin N) ℂ) (x : Mat N) (y : Mat M) :
    size (y*pad f w - pad f w*pin f x) ≤ defect (y*w - w*x) := by
  have he : y*pad f w - pad f w*pin f x = (y*w - w*x)*(col f)ᴴ := by
    rw [pad,pin,← Matrix.mul_assoc _ (col f*x),← Matrix.mul_assoc _ (col f),
      Matrix.mul_assoc w,BlockPin.iso,Matrix.mul_one,Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
  rw [he]
  exact bound f _

end
end Microstates.RectangularDefect
