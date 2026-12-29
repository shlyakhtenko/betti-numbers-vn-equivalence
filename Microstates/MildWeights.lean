import Microstates.MildPath
import Microstates.MildDiagonal

namespace Microstates.MildWeights
open MildDamping FieldSeries
noncomputable section
variable {I : Type} (w : Space I) (t s : ℝ)

def z (i : I) : ℂ := decay ((t-s)*(‖w‖^2/2)) * (Complex.I * (w i : ℂ))

theorem norm (i : I) :
    ‖z w t s i‖^2 = Real.exp (-(t-s)*‖w‖^2) * (w i)^2 := by
  rw [z,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs,decay,Complex.norm_real,Real.norm_eq_abs,sq_abs,sq,← Real.exp_add]
  congr 2
  ring

theorem bound (i : I) (hs : s ≤ t) : ‖z w t s i‖ ≤ |w i| := by
  rw [z,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (contraction
    (mul_nonneg (sub_nonneg.mpr hs) (by positivity)))

end
end Microstates.MildWeights
