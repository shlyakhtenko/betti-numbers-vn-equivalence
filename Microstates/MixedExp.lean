import Microstates.TraceEuler

namespace Microstates.MixedExp
open CStarAbsorption BlockProduct NormedSpace
open scoped ComplexOrder
noncomputable section
variable {A : Type} [CStarAlgebra A]

def rem (x : A) := exp x - 1 - x - (1/2:ℝ) • (x*x)
def err (x y : A) := (rem x + rem y) +
  ((exp x - 1 - x)*(exp y - 1) + x*(exp y - 1 - y))

theorem bound {x y : A} (hx : x ∈ skewAdjoint A) (hy : y ∈ skewAdjoint A)
    {r : ℝ} (a : ‖x‖ ≤ r) (b : ‖y‖ ≤ r) : ‖err x y‖ ≤ 4 * r^3 := by
  have h1 : ‖rem x‖ ≤ r^3 := (CubicExp.cubic hx).trans (pow_le_pow_left₀ (norm_nonneg _) a 3)
  have h2 : ‖rem y‖ ≤ r^3 := (CubicExp.cubic hy).trans (pow_le_pow_left₀ (norm_nonneg _) b 3)
  have h3 : ‖exp y - 1‖ ≤ r := by
    simpa [SplitExp.U] using (SplitExp.close hy (Set.right_mem_Icc.mpr zero_le_one)).trans b
  have h4 : ‖(exp x - 1 - x)*(exp y - 1)‖ ≤ r^3 := by
    rw [pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul ((SplitLinear.error hx).trans
      (pow_le_pow_left₀ (norm_nonneg _) a 2)) h3 (norm_nonneg _) (sq_nonneg _))
  have h5 : ‖x*(exp y - 1 - y)‖ ≤ r^3 := by
    rw [pow_succ']
    exact (norm_mul_le _ _).trans (mul_le_mul a ((SplitLinear.error hy).trans
      (pow_le_pow_left₀ (norm_nonneg _) b 2)) (norm_nonneg _) ((norm_nonneg _).trans a))
  unfold err
  apply (norm_add_le _ _).trans
  exact (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2))
    ((norm_add_le _ _).trans (add_le_add h4 h5))).trans_eq (by ring)

variable [PartialOrder A] [StarOrderedRing A] (τ : FaithfulTracialState A)

omit [StarOrderedRing A] in
theorem expansion (x y : A) :
    τ.positiveMap (err x y) = τ.positiveMap (exp x * exp y) - 1 -
      τ.positiveMap (x+y) - (1/2:ℂ) * τ.positiveMap ((x+y)*(x+y)) := by
  simp only [err,rem,← Complex.coe_smul,sub_mul,mul_sub,add_mul,mul_add,one_mul,mul_one,
    map_add,map_sub,map_smul,smul_eq_mul,τ.normalized,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_ofNat]
  rw [τ.tracial y x]
  ring

theorem estimate {x y : A} (hx : x ∈ skewAdjoint A) (hy : y ∈ skewAdjoint A)
    {r : ℝ} (a : ‖x‖ ≤ r) (b : ‖y‖ ≤ r) (h : τ.positiveMap (x+y) = 0) :
    ‖τ.positiveMap (exp x * exp y) - (1 + (1/2:ℂ) * τ.positiveMap ((x+y)*(x+y)))‖ ≤
      ‖tr τ‖ * (4*r^3) := by
  have e := expansion τ x y
  rw [h,sub_zero,sub_sub] at e
  rw [← e]
  exact ((tr τ).le_opNorm _).trans (mul_le_mul_of_nonneg_left (bound hx hy a b) (norm_nonneg (tr τ)))

end
end Microstates.MixedExp
