import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dyadic averaging in Proposition 2.3

Index the matrices by `n : ℕ`, so that the term with index zero corresponds to `X_{K/2}`.
This file treats the norm, trace and kernel arguments after testing by vectors.
-/

namespace Microstates.Averaging

open Filter
open scoped Topology

noncomputable section

def weight (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 1)

theorem weight_pos (n : ℕ) : 0 < weight n := by unfold weight; positivity

theorem weight_sum : HasSum weight 1 := by
  have h := hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) one_half_lt_one
  have hs := h.mul_right (1 / 2)
  norm_num at hs
  exact hs.congr_fun fun n => by simp [weight, pow_succ]

theorem first_moment : HasSum (fun n : ℕ => weight n * ((n : ℝ) + 1)) 2 := by
  have h := hasSum_coe_mul_geometric_of_norm_lt_one
    (r := (1 / 2 : ℝ)) (by norm_num)
  have hs := (hasSum_nat_add_iff' 1).mpr h
  norm_num at hs
  simpa [weight, mul_comm] using hs

theorem weighted_budget (B : ℝ) :
    HasSum (fun n : ℕ => weight n * (((n : ℝ) + 1) * B / 2)) B := by
  have h := first_moment.mul_right (B / 2)
  rw [show (2 : ℝ) * (B / 2) = B by ring] at h
  exact h.congr_fun fun n => by ring

section Jensen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Jensen's inequality for the squared norm of the dyadic average. We derive
absolute convergence from summability of the weighted squares. -/
theorem jensen [CompleteSpace E] (x : ℕ → E) (hs : Summable fun n => weight n * ‖x n‖ ^ 2) :
    Summable (fun n => weight n • x n) ∧
      ‖∑' n, weight n • x n‖ ^ 2 ≤ ∑' n, weight n * ‖x n‖ ^ 2 := by
  have hnorm : Summable (fun n => ‖weight n • x n‖) := by
    refine .of_nonneg_of_le (fun n => norm_nonneg _) ?_ (weight_sum.summable.add hs)
    intro n
    rw [norm_smul_of_nonneg (weight_pos n).le]
    have h : ‖x n‖ ≤ 1 + ‖x n‖ ^ 2 := by nlinarith [sq_nonneg (‖x n‖ - 1)]
    simpa only [mul_add, mul_one] using mul_le_mul_of_nonneg_left h (weight_pos n).le
  refine ⟨hnorm.of_norm, ?_⟩
  let a := ‖∑' n, weight n • x n‖
  have lower := mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hnorm)
    (show 0 ≤ 2 * a by unfold a; positivity)
  have upper := hasSum_le (f := fun n => (2 * a) * ‖weight n • x n‖)
    (fun n => show (2 * a) * ‖weight n • x n‖ ≤ weight n * a ^ 2 + weight n * ‖x n‖ ^ 2 by
      rw [norm_smul_of_nonneg (weight_pos n).le]
      nlinarith [mul_nonneg (weight_pos n).le (sq_nonneg (a - ‖x n‖))])
    (hnorm.hasSum.mul_left (2 * a)) ((weight_sum.mul_right (a ^ 2)).add hs.hasSum)
  change a ^ 2 ≤ _
  change 2 * a * a ≤ _ at lower
  linarith

/-- A linear-in-index budget of `(n+1) B / 2` for the squared norm gives budget `B`
for the average. Here the norm may be that of any Hilbert-space test. -/
theorem average_budget [CompleteSpace E] (x : ℕ → E) (B : ℝ)
    (bound : ∀ n : ℕ, ‖x n‖ ^ 2 ≤ ((n : ℝ) + 1) * B / 2) :
    Summable (fun n => weight n • x n) ∧ ‖∑' n, weight n • x n‖ ^ 2 ≤ B := by
  have step := fun n => mul_le_mul_of_nonneg_left (bound n) (weight_pos n).le
  have hs : Summable (fun n => weight n * ‖x n‖ ^ 2) :=
    .of_nonneg_of_le (fun n => mul_nonneg (weight_pos n).le (sq_nonneg _)) step
      (weighted_budget B).summable
  obtain ⟨hsum, hj⟩ := jensen x hs
  exact ⟨hsum, hj.trans (hasSum_le step hs.hasSum (weighted_budget B))⟩

/-- A nonnegative quadratic form evaluated on the average vanishes exactly when
it vanishes on every summand. The functional is linear in the operator variable.
For positive operators this tests the common kernel on one vector at a time. -/
theorem kernel_test (x : ℕ → E) (hs : Summable fun n => weight n • x n)
    (φ : E →L[ℝ] ℝ) (hn : ∀ n, 0 ≤ φ (x n)) :
    φ (∑' n, weight n • x n) = 0 ↔ ∀ n, φ (x n) = 0 := by
  have he : HasSum (fun n => weight n * φ (x n)) (φ (∑' n, weight n • x n)) := by
    simpa only [Function.comp_def, map_smul, smul_eq_mul] using hs.hasSum.map φ φ.continuous
  rw [← he.tsum_eq]
  constructor
  · intro h n
    have hle := he.summable.le_tsum n (fun m _ => mul_nonneg (weight_pos m).le (hn m))
    rw [h] at hle
    exact le_antisymm (nonpos_of_mul_nonpos_right hle (weight_pos n)) (hn n)
  · intro h
    simp [h]

end Jensen

/-- The scalar trace loss of the average is bounded by `B` if the loss for the
`n`th member is at most `B / (n+1)`. In the application `B = 2 C² / K`. -/
theorem trace_loss (a : ℕ → ℝ) (p B : ℝ) (hB : 0 ≤ B) (ha : ∀ n, 0 ≤ a n)
    (hp : ∀ n, a n ≤ p) (loss : ∀ n : ℕ, p - a n ≤ B / ((n : ℝ) + 1)) :
    p - (∑' n, weight n * a n) ≤ B := by
  have hs : Summable (fun n => weight n * a n) :=
    .of_nonneg_of_le (fun n => mul_nonneg (weight_pos n).le (ha n))
      (fun n => mul_le_mul_of_nonneg_left (hp n) (weight_pos n).le)
      (weight_sum.mul_right p).summable
  have h := hasSum_le (f := fun n => weight n * p - weight n * a n)
    (fun n => show weight n * p - weight n * a n ≤ weight n * B by
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left
        ((loss n).trans (div_le_self hB (by simp))) (weight_pos n).le)
    ((weight_sum.mul_right p).sub hs.hasSum) (weight_sum.mul_right B)
  simpa only [one_mul] using h

/-- The trace of any common support dominating all the summands is the whole
trace `p`, since each dyadic weight is positive and the individual losses vanish. -/
theorem support_trace (a : ℕ → ℝ) (p B r : ℝ)
    (loss : ∀ n : ℕ, p - a n ≤ B / ((n : ℝ) + 1)) (hr : r ≤ p) (dominates : ∀ n, a n ≤ r) :
    r = p := by
  have ht : Tendsto (fun n : ℕ => B / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_const_div_atTop_nhds_zero_nat B).comp (tendsto_add_atTop_nat 1)
  have hle : p - r ≤ 0 := ge_of_tendsto ht
    (Eventually.of_forall fun n => (sub_le_sub_left (dominates n) p).trans (loss n))
  exact le_antisymm hr (sub_nonpos.mp hle)

end

end Microstates.Averaging
