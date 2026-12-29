import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.Gronwall

/-! # Local existence for time-dependent multiplication equations -/
namespace CStarAbsorption
open scoped NNReal
variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]

omit [NormedAlgebra ℝ B] in
theorem multiplication_lipschitz (a : B) (K : ℝ≥0) (ha : ‖a‖ ≤ K) :
    LipschitzWith K (fun x : B => a * x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [dist_eq_norm, ← mul_sub]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))

variable [NormOneClass B]

theorem multiplication_picard (H : ℝ → B) (hH : Continuous H) (K : ℝ≥0)
    (hK : ∀ t, ‖H t‖ ≤ K) (ε : ℝ) (hε : 0 ≤ ε) (hsmall : (2 * K : ℝ) * ε ≤ 1) :
    IsPicardLindelof (fun t x => H t * x)
      (⟨0, by constructor <;> linarith⟩ : Set.Icc (-ε) ε) (1 : B) 1 0 (2 * K) K := by
  constructor
  · intro t _
    exact (multiplication_lipschitz (H t) K (hK t)).lipschitzOnWith
  · intro x _
    exact (hH.mul continuous_const).continuousOn
  · intro t _ x hx
    have hx' : ‖x - 1‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
    have hxnorm : ‖x‖ ≤ 2 := by
      have h := norm_add_le (x - 1) (1 : B)
      rw [sub_add_cancel, norm_one] at h
      linarith
    calc
      ‖H t * x‖ ≤ ‖H t‖ * ‖x‖ := norm_mul_le _ _
      _ ≤ (K : ℝ) * 2 := mul_le_mul (hK t) hxnorm (norm_nonneg _) K.coe_nonneg
      _ = _ := by simp [mul_comm]
  · simpa only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_one, NNReal.coe_zero,
      sub_zero, zero_sub, neg_neg, max_self] using hsmall

theorem multiplicationODE_local_exists [CompleteSpace B]
    (H : ℝ → B) (hH : Continuous H) (K : ℝ≥0) (hK : ∀ t, ‖H t‖ ≤ K) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ U : ℝ → B, U 0 = 1 ∧
      (∀ t ∈ Set.Icc (-ε) ε, HasDerivWithinAt U (H t * U t) (Set.Icc (-ε) ε) t) ∧
      ∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt U (H t * U t) t := by
  let ε : ℝ := 1 / (2 * ((K : ℝ) + 1))
  have hden : 0 < 2 * ((K : ℝ) + 1) := by positivity
  have hε : 0 < ε := one_div_pos.mpr hden
  have hsmall : (2 * K : ℝ) * ε ≤ 1 := by
    change (2 * (K : ℝ)) * (1 / (2 * ((K : ℝ) + 1))) ≤ 1
    rw [mul_one_div, div_le_one hden]
    linarith
  obtain ⟨U, hU0, hU⟩ :=
    (multiplication_picard H hH K hK ε hε.le hsmall).exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨ε, hε, U, hU0, hU, ?_⟩
  intro t ht
  exact (hU t (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

end CStarAbsorption
