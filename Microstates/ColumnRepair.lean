import Microstates.GramExtension
import Microstates.PolarControl
import Microstates.MatrixCut

namespace Microstates.ColumnRepair
open MatrixTuple MatrixSize
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {M : ℕ}
local instance matCStar (n : ℕ) : CStarAlgebra (Mat n) where

theorem root [NeZero M] (s : Mat M) (hs : 0 ≤ s) :
    size (s-1) ≤ size (s*s-1) := by
  have hu : IsUnit (s+1) := by
    simpa using FreeComplements.positive_shift_isUnit s hs (t := 1) one_pos
  let t := hu.unit
  have ht : 1 ≤ (t : Mat M) := le_add_of_nonneg_left hs
  have hn := CStarAlgebra.norm_le_norm_of_nonneg_of_le
    (CFC.inv_nonneg_of_nonneg t (zero_le_one.trans ht)) (CStarAlgebra.inv_le_one ht)
  have he : (s*s-1)*(↑t⁻¹ : Mat M) = s-1 := by
    have h : s*s-1 = (s-1)*(t : Mat M) := by
      change s*s-1 = (s-1)*(s+1)
      rw [sub_mul,mul_add,mul_one,one_mul]; abel
    rw [h,mul_assoc,Units.mul_inv,mul_one]
  rw [norm_one] at hn
  exact he ▸ (MatrixSize.right (s*s-1) (↑t⁻¹ : Mat M)).trans
    (mul_le_of_le_one_left (MatrixSize.nonneg _) hn)

theorem repair [NeZero M] {p : Mat M} (hp : IsStarProjection p)
    (z : Mat M) (hz : z*p = z) :
    ∃ u : unitary (Mat M), size (z - u.val*p) ≤ size (star z*z-p) := by
  have hq : 0 ≤ star z*z + (1-p) :=
    add_nonneg (star_mul_self_nonneg _) (star_mul_self_nonneg (1-p) |>.trans_eq (by
      rw [star_sub,star_one,hp.2,sub_mul,one_mul,mul_sub,mul_one,hp.1]; abel))
  let s := CFC.sqrt (star z*z + (1-p))
  have hs : 0 ≤ s := CFC.sqrt_nonneg _
  have he : s*s = star z*z + (1-p) := CFC.sqrt_mul_sqrt_self _ hq
  have hgram : (s*p)ᴴ * (s*p) = zᴴ * z := by
    have hza : p*star z = star z := by
      have e := congrArg star hz
      rw [star_mul,hp.2] at e
      exact e
    rw [← Matrix.star_eq_conjTranspose,← Matrix.star_eq_conjTranspose,star_mul,hp.2,
      hs.star_eq,mul_assoc,← mul_assoc s,he,add_mul,mul_assoc (star z),hz,
      sub_mul,one_mul,hp.1,sub_self,add_zero,← mul_assoc,hza]
  obtain ⟨u,hu⟩ := GramExtension.rotate _ _ hgram
  have hn : ‖p‖ ≤ 1 := by
    have h : ‖star p*p‖ = ‖p‖ * ‖p‖ := CStarRing.norm_star_mul_self
    rw [hp.2,hp.1] at h
    nlinarith
  refine ⟨u,?_⟩
  conv_lhs => rw [← hu]
  rw [← mul_sub,RelativeUnitary.isometry,show s*p-p = (s-1)*p by rw [sub_mul,one_mul]]
  refine (MatrixSize.right _ _).trans ((mul_le_of_le_one_left (MatrixSize.nonneg _) hn).trans
    ((root s hs).trans ?_))
  rw [he,show star z*z + (1-p)-1 = star z*z-p by abel]

end
end Microstates.ColumnRepair
