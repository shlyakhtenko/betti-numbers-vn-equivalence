import Microstates.SmallBall

namespace Microstates.GaussianAxis
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def refresh (v : E) (p : E × ℝ) : E :=
  p.1 - ⟪p.1,v⟫ • v + p.2 • v

theorem pairing (v t : E) (p : E × ℝ) :
    ⟪refresh v p,t⟫ = ⟪p.1,t - ⟪v,t⟫ • v⟫ + p.2 * ⟪v,t⟫ := by
  simp only [refresh,inner_add_left,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right]
  ring

theorem split (v : E) (hv : ‖v‖ = 1) (t : E) :
    ‖t - ⟪v,t⟫ • v‖^2 + ⟪v,t⟫^2 = ‖t‖^2 := by
  rw [norm_sub_sq_real,norm_smul,hv,Real.norm_eq_abs,mul_one,sq_abs,
    real_inner_smul_right,real_inner_comm t v]
  ring

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem measurable (v : E) : Measurable (refresh v) := by unfold refresh; fun_prop

theorem law (v : E) (hv : ‖v‖ = 1) :
    ((stdGaussian E).prod (gaussianReal 0 1)).map (refresh v) = stdGaussian E := by
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_apply,integral_map (measurable v).aemeasurable (by fun_prop)]
  simp_rw [pairing,Complex.ofReal_add,add_mul,Complex.exp_add,Complex.ofReal_mul]
  rw [integral_prod_mul (fun x : E => Complex.exp (↑⟪x,t - ⟪v,t⟫ • v⟫ * Complex.I))
    (fun z : ℝ => Complex.exp (↑z * ↑⟪v,t⟫ * Complex.I)),← charFun_apply]
  simp_rw [mul_comm _ (↑⟪v,t⟫ : ℂ)]
  rw [← charFun_apply_real,charFun_gaussianReal,charFun_stdGaussian,charFun_stdGaussian,
    ← Complex.exp_add]
  congr 1
  have h := congrArg Complex.ofReal (split v hv t)
  push_cast at h ⊢
  linear_combination -h / 2

end
end Microstates.GaussianAxis
