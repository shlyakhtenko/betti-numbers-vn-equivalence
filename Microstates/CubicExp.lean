import Microstates.SplitLinear

namespace Microstates.CubicExp
open NormedSpace SplitExp
noncomputable section
variable {A : Type} [CStarAlgebra A]

theorem cubic {x : A} (hx : x ∈ skewAdjoint A) :
    ‖exp x - 1 - x - (1/2:ℝ) • (x*x)‖ ≤ ‖x‖^3 := by
  letI : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  let f := fun t : ℝ => U x t - t • x - (t^2/2) • (x*x)
  have hd (t : ℝ) : HasDerivAt f ((U x t - 1 - t • x)*x) t := by
    have e : HasDerivAt (fun u : ℝ => u^2/2) t t := by
      have d := ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).div_const 2
      simpa only [one_mul,mul_one,← two_mul,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),sq] using d
    rw [sub_mul,sub_mul,one_mul,smul_mul_assoc]
    simpa only [one_smul,id_eq] using ((hasDerivAt_exp_smul_const x t).sub
      ((hasDerivAt_id' t).smul_const x)).sub (e.smul_const (x*x))
  have he (t : ℝ) (h : t ∈ Set.Icc (0:ℝ) 1) : ‖(U x t - 1 - t • x)*x‖ ≤ ‖x‖^3 := by
    have hs : t • x ∈ skewAdjoint A := by
      rw [skewAdjoint.mem_iff,star_smul,skewAdjoint.mem_iff.mp hx]
      simp
    have hn : ‖t • x‖ ≤ ‖x‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h.1]
      exact mul_le_of_le_one_left (norm_nonneg _) h.2
    rw [pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((SplitLinear.error hs).trans
      (pow_le_pow_left₀ (norm_nonneg _) hn _)) (norm_nonneg _))
  have h := move _ _ _ hd he (Set.right_mem_Icc.mpr zero_le_one)
  have e : f 1 - f 0 = exp x - 1 - x - (1/2:ℝ) • (x*x) := by
    simp [f,U]
    abel
  rwa [e] at h

end
end Microstates.CubicExp
