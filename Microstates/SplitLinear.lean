import Microstates.SplitExp

namespace Microstates.SplitLinear
open NormedSpace SplitExp
noncomputable section
variable {A : Type} [CStarAlgebra A]

theorem error {x : A} (hx : x ∈ skewAdjoint A) :
    ‖exp x - 1 - x‖ ≤ ‖x‖^2 := by
  letI : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  let f := fun t : ℝ => U x t - t • x
  have hd (t : ℝ) : HasDerivAt f ((U x t - 1)*x) t := by
    rw [sub_mul,one_mul]
    simpa only [one_smul,id_eq] using (hasDerivAt_exp_smul_const x t).sub
      ((hasDerivAt_id' t).smul_const x)
  have he (t : ℝ) (h : t ∈ Set.Icc (0:ℝ) 1) : ‖(U x t - 1)*x‖ ≤ ‖x‖^2 := by
    rw [sq]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (close hx h) (norm_nonneg _))
  have h := move _ _ _ hd he (Set.right_mem_Icc.mpr zero_le_one)
  simpa [f,U,sub_right_comm] using h

end
end Microstates.SplitLinear
