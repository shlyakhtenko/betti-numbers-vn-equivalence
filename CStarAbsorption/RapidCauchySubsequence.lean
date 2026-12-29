import Mathlib.Analysis.Normed.Group.Completeness

/-! Rapid Cauchy subsequences with summable geometrically weighted squared increments. -/
namespace CStarAbsorption

theorem geometric_weight_square (n : ℕ) :
    (2 : ℝ) ^ (n + 1) * ((1 / 2 : ℝ) ^ n) ^ 2 = 2 * (1 / 2 : ℝ) ^ n := by
  calc
    _ = 2 * ((2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) * (1 / 2 : ℝ) ^ n := by
      rw [pow_succ, pow_two]
      ring
    _ = _ := by rw [← mul_pow]; norm_num

theorem cauchy_exists_weighted_square_summable_subsequence {E : Type*}
    [PseudoMetricSpace E] (u : ℕ → E) (hu : CauchySeq u) :
    ∃ f : ℕ → ℕ, StrictMono f ∧
      Summable (fun n => (2 : ℝ) ^ (n + 1) * dist (u (f (n + 1))) (u (f n)) ^ 2) := by
  obtain ⟨f, hf, hb⟩ := Metric.exists_subseq_bounded_of_cauchySeq u hu
    (fun n => (1 / 2 : ℝ) ^ n) (fun n => by positivity)
  refine ⟨f, hf, Summable.of_nonneg_of_le (fun n => by positivity) ?_
    (summable_geometric_two.mul_left 2)⟩
  exact fun n => (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ dist_nonneg (hb n (f (n + 1)) (hf.monotone (Nat.le_succ n))).le 2)
    (by positivity)).trans_eq (geometric_weight_square n)
end CStarAbsorption
