import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace Microstates.EulerScalar
open Filter
open scoped Topology
noncomputable section

def z (d : ℝ) (n : ℕ) : ℂ := 1 + (-(d:ℂ)) / 2^n

theorem small {d : ℝ} (hd : 0 ≤ d) : ∀ᶠ n in atTop, ‖z d n‖ ≤ 1 := by
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
    (eventually_ge_atTop d)] with n hn
  have e : z d n = ((1 - d / 2^n : ℝ) : ℂ) := by simp [z,sub_eq_add_neg,neg_div]
  rw [e,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (sub_nonneg.mpr ((div_le_one (by positivity : (0:ℝ) < 2^n)).mpr hn))]
  exact sub_le_self _ (by positivity)

theorem approx (d : ℝ) : Tendsto (fun n => z d n ^ (2^n : ℕ)) atTop (𝓝 (Complex.exp (-d))) := by
  simpa [z,Function.comp_def] using (Complex.tendsto_one_add_div_pow_exp (-(d:ℂ))).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2))

theorem vanish (t M K : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => ((2^n : ℕ) : ℝ) *
      (K * (Real.sqrt (t/2^n) * M)^3 * K)) atTop (𝓝 0) := by
  have e : Tendsto (fun n : ℕ => t / (2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have h := e.sqrt.mul_const (t * K^2 * M^3)
  rw [Real.sqrt_zero,zero_mul] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  change Real.sqrt (t/2^n) * _ = _
  dsimp only
  rw [Nat.cast_pow,Nat.cast_ofNat,mul_pow,pow_succ (Real.sqrt _) 2,Real.sq_sqrt (by positivity)]
  field_simp

theorem limit (t M K d : ℝ) (ht : 0 ≤ t) (hd : 0 ≤ d) (f : ℕ → ℂ)
    (h : ∀ n, ‖z d n‖ ≤ 1 → ‖f n - z d n ^ (2^n : ℕ)‖ ≤
      ((2^n : ℕ) : ℝ) * (K * (Real.sqrt (t/2^n) * M)^3 * K)) :
    Tendsto f atTop (𝓝 (Complex.exp (-d))) := by
  have e : Tendsto (fun n => f n - z d n ^ (2^n : ℕ)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ (vanish t M K ht)
    filter_upwards [small hd] with n hn
    exact h n hn
  simpa using e.add (approx d)

end
end Microstates.EulerScalar
