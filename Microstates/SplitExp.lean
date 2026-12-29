import Microstates.FlowComparison
import Mathlib.Tactic.NoncommRing

namespace Microstates.SplitExp
open NormedSpace
noncomputable section
variable {A : Type*} [CStarAlgebra A]

theorem move {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f d : ℝ → E) (C : ℝ) (hd : ∀ t, HasDerivAt f (d t) t)
    (hc : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖d t‖ ≤ C) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ‖f s - f 0‖ ≤ C := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hd t).hasDerivWithinAt) hc (convex_Icc _ _) (Set.left_mem_Icc.mpr zero_le_one) hs
  apply h.trans
  rw [sub_zero,Real.norm_eq_abs,abs_of_nonneg hs.1]
  exact mul_le_of_le_one_right ((norm_nonneg _).trans (hc s hs)) hs.2

def U (x : A) (s : ℝ) := exp (s • x)

theorem unit {x : A} (hx : x ∈ skewAdjoint A) (s : ℝ) : U x s ∈ unitary A := by
  letI : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  apply exp_mem_unitary_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff,star_smul,skewAdjoint.mem_iff.mp hx]
  simp

theorem close {x : A} (hx : x ∈ skewAdjoint A) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ‖U x s - 1‖ ≤ ‖x‖ := by
  letI : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have h := move (U x) (fun t => U x t * x) ‖x‖ (hasDerivAt_exp_smul_const x)
    (fun t _ => le_of_eq (CStarRing.norm_coe_unitary_mul ⟨U x t,unit hx t⟩ x)) hs
  simpa [U] using h

def F (x y : A) (t : ℝ) := U x t * U y t * U (-(x+y)) t
def D (x y : A) (t : ℝ) := U x t * (x * U y t - U y t * x) * U (-(x+y)) t

theorem deriv (x y : A) (t : ℝ) : HasDerivAt (F x y) (D x y t) t := by
  letI : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have e : (U x t*x*U y t + U x t*(U y t*y))*U (-(x+y)) t +
      U x t*U y t*(-(x+y)*U (-(x+y)) t) = D x y t := by
    unfold D
    noncomm_ring
  rw [← e]
  exact ((hasDerivAt_exp_smul_const x t).mul (hasDerivAt_exp_smul_const y t)).mul
    (hasDerivAt_exp_smul_const' (-(x+y)) t)

theorem speed {x y : A} (hx : x ∈ skewAdjoint A) (hy : y ∈ skewAdjoint A)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : ‖D x y t‖ ≤ 2 * (‖x‖ * ‖y‖) := by
  have hz := unit (neg_mem (add_mem hx hy)) t
  unfold D
  apply le_trans (le_of_eq (CStarRing.norm_mul_coe_unitary _ ⟨_,hz⟩))
  apply le_trans (le_of_eq (CStarRing.norm_coe_unitary_mul ⟨_,unit hx t⟩ _))
  rw [show x * U y t - U y t * x = x * (U y t - 1) - (U y t - 1)*x by noncomm_ring,two_mul]
  apply (norm_sub_le _ _).trans
  exact add_le_add ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (close hy ht) (norm_nonneg _)))
    ((norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (close hy ht) (norm_nonneg _)).trans_eq
      (mul_comm _ _)))

theorem quadratic {x y : A} (hx : x ∈ skewAdjoint A) (hy : y ∈ skewAdjoint A)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : ‖F x y t - 1‖ ≤ 2 * (‖x‖ * ‖y‖) := by
  have h := move _ _ _ (deriv x y) (speed hx hy) ht
  simpa [F,U] using h

end
end Microstates.SplitExp
