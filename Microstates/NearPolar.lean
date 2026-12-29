import FreeComplements.Operator.ClosedCutoffSqrt
import Mathlib.Tactic.Linarith

namespace Microstates.NearPolar
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]

theorem root (s : A) (hs : 0 ≤ s) : ‖s-1‖ ≤ ‖s*s-1‖ := by
  have hu : IsUnit (s+1) := by
    simpa using FreeComplements.positive_shift_isUnit s hs (t := 1) one_pos
  let t := hu.unit
  have ht : 1 ≤ (t : A) := le_add_of_nonneg_left hs
  have hn := CStarAlgebra.norm_le_norm_of_nonneg_of_le
    (CFC.inv_nonneg_of_nonneg t (zero_le_one.trans ht)) (CStarAlgebra.inv_le_one ht)
  have he : (s*s-1)*(↑t⁻¹ : A) = s-1 := by
    have h : s*s-1 = (s-1)*(t : A) := by
      change s*s-1 = (s-1)*(s+1)
      rw [sub_mul,mul_add,mul_one,one_mul]; abel
    rw [h,mul_assoc,Units.mul_inv,mul_one]
  rw [norm_one] at hn
  exact he ▸ (norm_mul_le (s*s-1) (↑t⁻¹ : A)).trans
    (mul_le_of_le_one_right (norm_nonneg _) hn)

omit [PartialOrder A] [StarOrderedRing A] in
theorem gram (w : A) (h : ‖w-1‖ ≤ 1/4) : ‖star w*w-1‖ ≤ 3/4 := by
  have hw := norm_add_le (w-1) 1
  rw [sub_add_cancel,norm_one] at hw
  have he : star w*w-1 = star w*(w-1)+star (w-1) := by
    rw [mul_sub,mul_one,star_sub,star_one]; abel
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_mul_le _ _) _).trans ?_)
  rw [norm_star,norm_star]
  nlinarith [mul_le_mul h (show ‖w‖ ≤ 5/4 by linarith) (norm_nonneg _) (by norm_num)]

theorem factor (w : A) (h : ‖w-1‖ ≤ 1/4) :
    ∃ u : unitary A, ∃ s : A, star s = s ∧ ‖s-1‖ ≤ 3/4 ∧ w = u.val*s := by
  have hw : IsUnit w := by
    have he : ‖1-w‖ < 1 := by rw [norm_sub_rev]; linarith
    simpa using isUnit_one_sub_of_norm_lt_one he
  have hp := star_mul_self_nonneg w
  let s := ((CFC.isUnit_sqrt_iff _ hp).mpr (hw.star.mul hw)).unit
  have hs : 0 ≤ (s : A) := CFC.sqrt_nonneg _
  have e : (s : A)*(s : A) = star w*w := CFC.sqrt_mul_sqrt_self _ hp
  let u := w*(↑s⁻¹ : A)
  have h₁ : star u*u = 1 := by
    unfold u
    rw [star_mul,(CFC.inv_nonneg_of_nonneg s hs).star_eq,← mul_assoc,mul_assoc _ (star w),
      ← e,← mul_assoc,Units.inv_mul,one_mul,Units.mul_inv]
  have hi : IsUnit u := hw.mul (s⁻¹).isUnit
  have h₂ : u*star u = 1 := hi.mul_left_inj.mp (by rw [mul_assoc,h₁,mul_one,one_mul])
  exact ⟨⟨u,h₁,h₂⟩,s,hs.star_eq,(root _ hs).trans (by rw [e]; exact gram w h),
    by change w = w*(↑s⁻¹ : A)*s; rw [mul_assoc,Units.inv_mul,mul_one]⟩

end Microstates.NearPolar
