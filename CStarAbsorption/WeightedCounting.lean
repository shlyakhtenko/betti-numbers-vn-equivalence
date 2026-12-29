import CStarAbsorption.SmallSupportCounting
import CStarAbsorption.GoodPrefixTuples
import Mathlib.Analysis.Normed.Module.Basic

/-! # Weighted counting estimates for negligible moment contributions -/
namespace CStarAbsorption
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem normalized_sum_norm_le_card {I : Type*} (s : Finset I) (w : I → E)
    (hw : ∀ i ∈ s, ‖w i‖ ≤ 1) (c : ℝ) (hc : 0 ≤ c) :
    ‖c⁻¹ • ∑ i ∈ s, w i‖ ≤ (s.card : ℝ) / c := by
  have hs : ‖∑ i ∈ s, w i‖ ≤ (s.card : ℝ) := by
    calc
      _ ≤ ∑ i ∈ s, ‖w i‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ s, (1 : ℝ) := Finset.sum_le_sum hw
      _ = _ := by simp
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hc)]
  calc
    _ ≤ c⁻¹ * (s.card : ℝ) := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hc)
    _ = _ := by ring

open Filter in
theorem normalized_smallSupport_sum_tendsto_zero (L p : ℕ)
    (w : ∀ N : ℕ, (Fin L → Fin N) → E)
    (hw : ∀ N x, x ∈ wordsWithSupportBelow N L p → ‖w N x‖ ≤ 1) :
    Tendsto (fun N : ℕ => ((N : ℝ) ^ p)⁻¹ •
      ∑ x ∈ wordsWithSupportBelow N L p, w N x) atTop (nhds 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ (normalized_smallSupport_tendsto_zero L p)
  intro N
  exact normalized_sum_norm_le_card _ _ (hw N) _ (by positivity)

open Filter in
theorem normalized_nonfreePrefix_card_tendsto_zero {ι : Type*}
    (a b : ι) (hab : a ≠ b) (M : ℕ → ℕ) (hM : ∀ m, 1 < M m) (p : ℕ) :
    Tendsto (fun m : ℕ => ((nonfreePrefixTuples a b (M m) m (p + 1)).card : ℝ) /
      (m : ℝ) ^ (p + 1)) atTop (nhds 0) := by
  have hr : Tendsto (fun m : ℕ => (m : ℝ) ^ p / (m : ℝ) ^ (p + 1))
      atTop (nhds 0) :=
    (tendsto_pow_div_pow_atTop_zero (𝕜 := ℝ) (Nat.lt_succ_self p)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim := (hr.mul_const ((2 * (p + 1) + 2 * (p + 1) ^ 2 : ℕ) : ℝ)).mul_const
    ((2 : ℝ) ^ (p + 1))
  simp only [zero_mul] at hlim
  apply squeeze_zero (fun m => by positivity) _ hlim
  intro m
  have hc : ((nonfreePrefixTuples a b (M m) m (p + 1)).card : ℝ) ≤
      (((2 * (p + 1) + 2 * (p + 1) ^ 2) * m ^ p * 2 ^ (p + 1) : ℕ) : ℝ) := by
    exact_mod_cast card_nonfreePrefixTuples_le (p := p) a b hab (M m) m (hM m)
  have hd := div_le_div_of_nonneg_right hc
    (show (0 : ℝ) ≤ (m : ℝ) ^ (p + 1) by positivity)
  convert hd using 1
  push_cast
  ring

open Filter in
theorem normalized_nonfreePrefix_sum_tendsto_zero {ι : Type*}
    (a b : ι) (hab : a ≠ b) (M : ℕ → ℕ) (hM : ∀ m, 1 < M m) (p : ℕ)
    (w : ∀ m : ℕ, (Fin (p + 1) → Fin m × Bool) → E)
    (hw : ∀ m x, x ∈ nonfreePrefixTuples a b (M m) m (p + 1) → ‖w m x‖ ≤ 1) :
    Tendsto (fun m : ℕ => ((m : ℝ) ^ (p + 1))⁻¹ •
      ∑ x ∈ nonfreePrefixTuples a b (M m) m (p + 1), w m x) atTop (nhds 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _
    (normalized_nonfreePrefix_card_tendsto_zero a b hab M hM p)
  intro m
  exact normalized_sum_norm_le_card _ _ (hw m) _ (by positivity)

open Filter in
theorem normalized_nonfreePrefix_pattern_sum_tendsto_zero {ι J : Type*} [Fintype J]
    (a b : ι) (hab : a ≠ b) (M : ℕ → ℕ) (hM : ∀ m, 1 < M m) (p : ℕ)
    (w : ∀ m : ℕ, (Fin (p + 1) → Fin m × Bool) → J → E)
    (hw : ∀ m x, x ∈ nonfreePrefixTuples a b (M m) m (p + 1) → ∀ j, ‖w m x j‖ ≤ 1) :
    Tendsto (fun m : ℕ => ((m : ℝ) ^ (p + 1))⁻¹ •
      ∑ x ∈ nonfreePrefixTuples a b (M m) m (p + 1), ∑ j : J, w m x j)
      atTop (nhds 0) := by
  have ht (j : J) := normalized_nonfreePrefix_sum_tendsto_zero a b hab M hM p
    (fun m x => w m x j) (fun m x hx => hw m x hx j)
  have hs := tendsto_finsetSum Finset.univ (fun j _ => ht j)
  simp only [Finset.sum_const_zero, ← Finset.smul_sum] at hs
  convert hs using 1
  funext m
  congr 1
  exact Finset.sum_comm

end CStarAbsorption
