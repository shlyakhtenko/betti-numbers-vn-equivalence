import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace Microstates.PaddingRatio
open Filter Topology
noncomputable section

def copies (a : ℝ) (K N : ℕ) := ⌊((1-a)/a/K)*N⌋₊
def ratio (a : ℝ) (K N : ℕ) := (N : ℝ)/(N+K*(copies a K N : ℝ))

variable {a : ℝ} (ha : 0 < a) (hb : a ≤ 1) {K : ℕ} (hk : 0 < K)

include ha hb hk in
theorem limit : Tendsto (ratio a K) atTop (𝓝 a) := by
  have hk' : (0 : ℝ) < K := by exact_mod_cast hk
  have hv := (tendsto_nat_floor_mul_div_atTop
    (show 0 ≤ (1-a)/a/K from div_nonneg (div_nonneg (sub_nonneg.mpr hb) ha.le) hk'.le)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have he : 1 + K*((1-a)/a/K) = a⁻¹ := by field_simp; ring
  have hl := (tendsto_const_nhds (x := (1 : ℝ))).add (hv.const_mul (K:ℝ))
  rw [he] at hl
  have hi := hl.inv₀ (inv_ne_zero ha.ne')
  rw [inv_inv] at hi
  apply hi.congr'
  filter_upwards [eventually_gt_atTop 0] with N hn
  change (1+K*((copies a K N : ℝ)/N))⁻¹ = _
  unfold ratio
  have hn' : (0 : ℝ) < N := by exact_mod_cast hn
  rw [← mul_div_assoc,← div_self hn'.ne',← add_div,inv_div]

include ha hb hk in
theorem bound (N : ℕ) :
    ((N+K*copies a K N : ℕ) : ℝ) ≤ a⁻¹*N := by
  have hk' : (0 : ℝ) < K := by exact_mod_cast hk
  have h := Nat.floor_le (show 0 ≤ (1-a)/a/K*N from mul_nonneg
    (div_nonneg (div_nonneg (sub_nonneg.mpr hb) ha.le) hk'.le) (Nat.cast_nonneg _))
  rw [Nat.cast_add,Nat.cast_mul]
  refine (add_le_add_right (mul_le_mul_of_nonneg_left h hk'.le) (N:ℝ)).trans_eq ?_
  field_simp
  ring

theorem interval (a : ℝ) (K N : ℕ) (hn : 0 < N) : 0 ≤ ratio a K N ∧ ratio a K N ≤ 1 := by
  have hn' : (0 : ℝ) < N := by exact_mod_cast hn
  unfold ratio
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (by positivity))⟩

end
end Microstates.PaddingRatio
