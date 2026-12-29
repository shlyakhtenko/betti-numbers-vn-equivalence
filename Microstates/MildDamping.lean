import Microstates.TraceEuler
import Microstates.SplitLinear

namespace Microstates.MildDamping
open CStarAbsorption BlockProduct NormedSpace
open scoped ComplexOrder
noncomputable section

def decay (a : ℝ) : ℂ := (Real.exp (-a) : ℂ)

theorem add (a b : ℝ) : decay (a+b) = decay a * decay b := by
  simp [decay,Real.exp_add,mul_comm]

theorem contraction {a : ℝ} (ha : 0 ≤ a) : ‖decay a‖ ≤ 1 := by
  rw [decay, Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)

theorem linear {a : ℝ} (ha : 0 ≤ a) : ‖1 - decay a‖ ≤ a := by
  rw [decay,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)))]
  linarith [Real.add_one_le_exp (-a)]

theorem quadratic {a : ℝ} (ha : 0 ≤ a) : ‖decay a - (1 - (a : ℂ))‖ ≤ a^2 := by
  have h : 1 - a ≤ Real.exp (-a) := by linarith [Real.add_one_le_exp (-a)]
  rw [decay,← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h)]
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp a) (Real.exp_pos (-a)).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at he
  nlinarith [mul_le_mul_of_nonneg_left h ha]

variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A)

theorem mean_error {x : A} (hx : x ∈ skewAdjoint A) (hz : τ.positiveMap x = 0)
    {a : ℝ} (ha : 0 ≤ a) (hv : τ.positiveMap (x*x) = -2*(a:ℂ)) :
    ‖τ.positiveMap (exp x) - decay a‖ ≤ ‖tr τ‖ * ‖x‖^3 + a^2 := by
  have h := TraceEuler.localError τ hx hz
  rw [hv,show (1:ℂ) + 1/2 * (-2*(a:ℂ)) = 1 - a by ring] at h
  exact (norm_sub_le_norm_sub_add_norm_sub _ (1-(a:ℂ)) _).trans
    (add_le_add h (by rw [norm_sub_rev]; exact quadratic ha))

def remainder (x : A) (a : ℝ) := exp x - τ.positiveMap (exp x) • (1:A) - decay a • x

omit [StarOrderedRing A] in
theorem centered {x : A} (hz : τ.positiveMap x = 0) (a : ℝ) :
    τ.positiveMap (remainder τ x a) = 0 := by
  simp only [remainder,map_sub,map_smul,τ.normalized,hz,smul_eq_mul,mul_one,mul_zero,sub_self]

theorem bound [Nontrivial A] {x : A} (hx : x ∈ skewAdjoint A)
    (hz : τ.positiveMap x = 0) {a : ℝ} (ha : 0 ≤ a) :
    ‖remainder τ x a‖ ≤ (1 + ‖tr τ‖) * ‖x‖^2 + a * ‖x‖ := by
  have he : remainder τ x a = (exp x - 1 - x - τ.positiveMap (exp x - 1 - x) • (1:A)) +
      (1 - decay a) • x := by
    simp only [remainder,map_sub,τ.normalized,hz,sub_zero,sub_smul,one_smul]
    abel
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [add_mul,one_mul]
    refine (norm_sub_le _ _).trans (add_le_add (SplitLinear.error hx) ?_)
    rw [norm_smul,norm_one,mul_one]
    exact ((tr τ).le_opNorm _).trans (mul_le_mul_of_nonneg_left (SplitLinear.error hx) (norm_nonneg _))
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (linear ha) (norm_nonneg _)

end
end Microstates.MildDamping
