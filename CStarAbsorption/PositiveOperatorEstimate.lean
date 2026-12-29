import CStarAbsorption.StrongOperatorOrder
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-! The quadratic-form estimate underlying monotone strong convergence. -/
namespace CStarAbsorption

theorem positiveOperator_norm_apply_sq_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (hT : 0 ≤ T) (ξ : H) :
    ‖T ξ‖ ^ 2 ≤ ‖T‖ * (inner ℂ (T ξ) ξ).re := by
  let A := CFC.sqrt T
  have hs : star A * A = T := by
    dsimp [A]
    rw [(CFC.sqrt_nonneg T).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self T hT]
  have hi : (inner ℂ (T ξ) ξ).re = ‖A ξ‖ ^ 2 := by
    rw [← hs, ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (A ξ)
  rw [hi, ← hs, CStarRing.norm_star_mul_self, ContinuousLinearMap.mul_apply]
  have hb := (star A).le_opNorm (A ξ)
  rw [norm_star] at hb
  have hp := pow_le_pow_left₀ (norm_nonneg _) hb 2
  simpa only [mul_pow, pow_two, mul_assoc, mul_left_comm, mul_comm] using hp

theorem operator_quadraticForm_mono {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S T : H →L[ℂ] H) (h : S ≤ T) (ξ : H) :
    (inner ℂ (S ξ) ξ).re ≤ (inner ℂ (T ξ) ξ).re := by
  have hp := ((ContinuousLinearMap.le_def S T).mp h).re_inner_nonneg_left ξ
  simpa only [ContinuousLinearMap.sub_apply, inner_sub_left, map_sub, sub_nonneg] using hp

theorem operator_quadraticForm_le_bound {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (M : ℝ) (hT : ‖T‖ ≤ M) (ξ : H) :
    (inner ℂ (T ξ) ξ).re ≤ M * ‖ξ‖ ^ 2 := by
  calc
    (inner ℂ (T ξ) ξ).re ≤ ‖inner ℂ (T ξ) ξ‖ := Complex.re_le_norm _
    _ ≤ ‖T ξ‖ * ‖ξ‖ := norm_inner_le_norm _ _
    _ ≤ (M * ‖ξ‖) * ‖ξ‖ := mul_le_mul_of_nonneg_right
      ((T.le_opNorm ξ).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _)))
      (norm_nonneg _)
    _ = M * ‖ξ‖ ^ 2 := by ring

theorem monotone_operator_quadraticForm_tendsto {H I : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I]
    (T : I → H →L[ℂ] H) (hmono : Monotone T)
    (M : ℝ) (hbound : ∀ i, ‖T i‖ ≤ M) (ξ : H) :
    Filter.Tendsto (fun i => (inner ℂ (T i ξ) ξ).re) Filter.atTop
      (nhds (⨆ i, (inner ℂ (T i ξ) ξ).re)) := by
  apply tendsto_atTop_ciSup
  · intro i j hij
    exact operator_quadraticForm_mono _ _ (hmono hij) ξ
  · refine ⟨M * ‖ξ‖ ^ 2, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact operator_quadraticForm_le_bound _ M (hbound i) ξ

theorem monotone_operator_vector_difference_sq_le {H I : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Preorder I] (T : I → H →L[ℂ] H) (hmono : Monotone T)
    (M : ℝ) (hbound : ∀ i, ‖T i‖ ≤ M) {i j : I} (hij : i ≤ j) (ξ : H) :
    ‖T j ξ - T i ξ‖ ^ 2 ≤
      (2 * M) * ((inner ℂ (T j ξ) ξ).re - (inner ℂ (T i ξ) ξ).re) := by
  have hp : 0 ≤ T j - T i := sub_nonneg.mpr (hmono hij)
  have he := positiveOperator_norm_apply_sq_le (T j - T i) hp ξ
  have hb : ‖T j - T i‖ ≤ 2 * M := by
    have hb' := (norm_sub_le (T j) (T i)).trans (add_le_add (hbound j) (hbound i))
    linarith
  have hq : 0 ≤ (inner ℂ ((T j - T i) ξ) ξ).re :=
    ((ContinuousLinearMap.nonneg_iff_isPositive _).mp hp).re_inner_nonneg_left ξ
  have hh := he.trans (mul_le_mul_of_nonneg_right hb hq)
  simpa only [ContinuousLinearMap.sub_apply, inner_sub_left, map_sub] using hh

end CStarAbsorption
