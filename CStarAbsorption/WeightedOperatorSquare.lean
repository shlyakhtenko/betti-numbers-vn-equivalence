import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Intervals

/-! Weighted operator-square bounds and their passage to strong limits. -/
namespace CStarAbsorption
open Filter
open scoped BigOperators Topology

theorem weighted_norm_sum_sq_le {E I : Type*} [NormedAddCommGroup E]
    (s : Finset I) (v : I → E) (w : I → ℝ) (hw : ∀ i ∈ s, 0 < w i)
    (hs : ∑ i ∈ s, (w i)⁻¹ ≤ 1) :
    ‖∑ i ∈ s, v i‖ ^ 2 ≤ ∑ i ∈ s, w i * ‖v i‖ ^ 2 := by
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (r := fun i => ‖v i‖) (f := fun i => (w i)⁻¹)
    (g := fun i => w i * ‖v i‖ ^ 2)
    (fun i hi => (inv_pos.mpr (hw i hi)).le)
    (fun i hi => mul_nonneg (hw i hi).le (sq_nonneg _))
    (fun i hi => by simp only [← mul_assoc, inv_mul_cancel₀ (hw i hi).ne', one_mul, le_refl])
  have hn := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s v) 2
  exact hn.trans (hcs.trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hs
      (Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi).le (sq_nonneg _))))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem operator_starSquare_quadratic (T : H →L[ℂ] H) (ξ : H) :
    (inner ℂ ((star T * T) ξ) ξ).re = ‖T ξ‖ ^ 2 := by
  simpa only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left] using inner_self_eq_norm_sq (𝕜 := ℂ) (T ξ)


theorem operator_starSquare_le_of_quadratic (T Q : H →L[ℂ] H) (hQ : 0 ≤ Q)
    (h : ∀ ξ, ‖T ξ‖ ^ 2 ≤ (inner ℂ (Q ξ) ξ).re) : star T * T ≤ Q := by
  refine (ContinuousLinearMap.le_def _ _).mpr
    (ContinuousLinearMap.isPositive_def'.mpr
      ⟨hQ.isSelfAdjoint.sub (star_mul_self_nonneg T).isSelfAdjoint, ?_⟩)
  intro ξ
  change 0 ≤ (inner ℂ ((Q - star T * T) ξ) ξ).re
  simpa only [ContinuousLinearMap.sub_apply, inner_sub_left, Complex.sub_re,
    operator_starSquare_quadratic, sub_nonneg] using h ξ

theorem operator_weighted_starSquare_quadratic {I : Type*} (s : Finset I)
    (T : I → H →L[ℂ] H) (w : I → ℝ) (ξ : H) :
    (inner ℂ ((∑ i ∈ s, w i • (star (T i) * T i)) ξ) ξ).re =
      ∑ i ∈ s, w i * ‖T i ξ‖ ^ 2 := by
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, sum_inner,
    Complex.re_sum, inner_smul_left_eq_star_smul, starRingEnd_apply, star_trivial, Complex.smul_re,
    smul_eq_mul, operator_starSquare_quadratic]

theorem weighted_operator_sum_starSquare_le {I : Type*} (s : Finset I)
    (T : I → H →L[ℂ] H) (w : I → ℝ) (hw : ∀ i ∈ s, 0 < w i)
    (hs : ∑ i ∈ s, (w i)⁻¹ ≤ 1) :
    star (∑ i ∈ s, T i) * (∑ i ∈ s, T i) ≤ ∑ i ∈ s, w i • (star (T i) * T i) := by
  refine operator_starSquare_le_of_quadratic _ _
    (Finset.sum_nonneg fun i hi => smul_nonneg (hw i hi).le (star_mul_self_nonneg _))
    (fun ξ => ?_)
  rw [operator_weighted_starSquare_quadratic, ContinuousLinearMap.sum_apply]
  exact weighted_norm_sum_sq_le s (fun i => T i ξ) w hw hs

theorem operator_starSquare_quadratic_le (T Q : H →L[ℂ] H) (h : star T * T ≤ Q)
    (ξ : H) : ‖T ξ‖ ^ 2 ≤ (inner ℂ (Q ξ) ξ).re := by
  have hp := ((ContinuousLinearMap.le_def _ _).mp h).re_inner_nonneg_left ξ
  change 0 ≤ (inner ℂ ((Q - star T * T) ξ) ξ).re at hp
  simpa only [ContinuousLinearMap.sub_apply, inner_sub_left, Complex.sub_re,
    operator_starSquare_quadratic, sub_nonneg] using hp

theorem strong_limit_starSquare_le {I : Type*} (l : Filter I) [NeBot l]
    (T : I → H →L[ℂ] H) (S Q : H →L[ℂ] H)
    (hb : ∀ᶠ i in l, star (T i) * T i ≤ Q)
    (hlim : ∀ ξ, Tendsto (fun i => T i ξ) l (𝓝 (S ξ))) : star S * S ≤ Q := by
  obtain ⟨i, hi⟩ := hb.exists
  refine operator_starSquare_le_of_quadratic S Q ((star_mul_self_nonneg (T i)).trans hi)
    (fun ξ => ?_)
  exact le_of_tendsto ((hlim ξ).norm.pow 2)
    (hb.mono fun j hj => operator_starSquare_quadratic_le (T j) Q hj ξ)

theorem geometric_inverse_weights_sum_le_one (s : Finset ℕ) :
    ∑ i ∈ s, ((2 : ℝ) ^ (i + 1))⁻¹ ≤ 1 := by
  have h : HasSum (fun i : ℕ => ((2 : ℝ) ^ (i + 1))⁻¹) 1 := by
    simpa [div_eq_mul_inv, pow_succ, mul_comm] using hasSum_geometric_two' (1 : ℝ)
  exact sum_le_hasSum s (fun i _ => by positivity) h

theorem geometric_operator_increment_square_le (x : ℕ → H →L[ℂ] H)
    (n m : ℕ) (hnm : n ≤ m) :
    star (x m - x n) * (x m - x n) ≤
      ∑ k ∈ Finset.Ico n m, (2 : ℝ) ^ (k + 1) •
        (star (x (k + 1) - x k) * (x (k + 1) - x k)) := by
  simpa only [Finset.sum_Ico_sub x hnm] using
    weighted_operator_sum_starSquare_le (Finset.Ico n m) (fun k => x (k + 1) - x k)
      (fun k => (2 : ℝ) ^ (k + 1)) (fun k _ => by positivity)
      (geometric_inverse_weights_sum_le_one (Finset.Ico n m))
end CStarAbsorption
