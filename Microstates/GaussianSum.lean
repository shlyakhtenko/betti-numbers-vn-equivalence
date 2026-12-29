import Microstates.GaussianCost

namespace Microstates.GaussianSum
open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

def combine (p d : ℝ) (z : E × E) := √p • z.1 + √d • z.2

theorem measurable (p d : ℝ) : Measurable (combine (E := E) p d) := by
  unfold combine
  fun_prop

theorem law {p d : ℝ} (hp : 0 ≤ p) (hd : 0 ≤ d) :
    ((stdGaussian E).prod (stdGaussian E)).map (combine p d) =
      (stdGaussian E).map (fun z => √(p+d) • z) := by
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_apply,charFun_apply,integral_map (measurable p d).aemeasurable (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)]
  have h (a : ℝ) (x : E) : ⟪a • x,t⟫ = ⟪x,a • t⟫ := by
    rw [real_inner_smul_left,real_inner_smul_right]
  simp_rw [combine,inner_add_left,h,Complex.ofReal_add,add_mul,Complex.exp_add]
  rw [integral_prod_mul (fun x : E => Complex.exp (↑⟪x,√p • t⟫ * Complex.I))
    (fun y : E => Complex.exp (↑⟪y,√d • t⟫ * Complex.I)),← charFun_apply,← charFun_apply,
    ← charFun_apply,charFun_stdGaussian,charFun_stdGaussian,charFun_stdGaussian,← Complex.exp_add]
  congr 1
  simp only [← Complex.ofReal_pow,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,sq_sqrt hp,
    sq_sqrt hd,sq_sqrt (add_nonneg hp hd),Complex.ofReal_mul,Complex.ofReal_add]
  ring

end
end Microstates.GaussianSum
