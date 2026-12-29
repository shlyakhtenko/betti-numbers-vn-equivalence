import Microstates.EdgeInterval
import CStarAbsorption.CutoffIntegral

namespace Microstates.SignApprox
open CStarAbsorption MeasureTheory Filter
open scoped Topology
noncomputable section

def eps (n : ℕ) : ℝ := 1 / (n+1 : ℝ)
theorem pos (n : ℕ) : 0 < eps n := by unfold eps; positivity

def approx (n : ℕ) : C(ℝ,ℂ) :=
  ⟨fun t => Complex.ofReal (t / (|t| + eps n)),
    Complex.continuous_ofReal.comp (continuous_id.div (continuous_id.abs.add continuous_const)
      (fun _ => (add_pos_of_nonneg_of_pos (abs_nonneg _) (pos n)).ne'))⟩

theorem norm (n : ℕ) (t : ℝ) : ‖approx n t‖ ≤ 1 := by
  change ‖Complex.ofReal _‖ ≤ _
  rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos
    (add_pos_of_nonneg_of_pos (abs_nonneg _) (pos n)),div_le_one
      (add_pos_of_nonneg_of_pos (abs_nonneg _) (pos n))]
  exact le_add_of_nonneg_right (pos n).le

theorem odd (n : ℕ) (t : ℝ) : approx n (-t) = -approx n t := by
  simp [approx,abs_neg,neg_div]

theorem adj (n : ℕ) : star (approx n) = approx n := by
  ext t
  simp [approx]

def sign (t : ℝ) := Complex.ofReal (t / |t|)

theorem tend (t : ℝ) (h : t ≠ 0) :
    Tendsto (fun n => approx n t) atTop (𝓝 (sign t)) := by
  have lim : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have a := (tendsto_const_nhds (x := |t|)).add lim
  rw [add_zero] at a
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := t)).div a (abs_ne_zero.mpr h))

theorem square (t : ℝ) (h : t ≠ 0) : sign t * sign t = 1 := by
  unfold sign
  rw [← Complex.ofReal_mul,← sq,div_pow,sq_abs,div_self (pow_ne_zero 2 h),Complex.ofReal_one]

theorem recover (t : ℝ) (h : t ≠ 0) : sign t * Complex.ofReal |t| = t := by
  rw [sign,← Complex.ofReal_mul,div_mul_cancel₀ _ (abs_ne_zero.mpr h)]

end
end Microstates.SignApprox
