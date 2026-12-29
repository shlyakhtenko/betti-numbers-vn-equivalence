import FreeComplements.Operator.CoefficientControl
namespace FreeComplements
open Complementation

/-- The exact sum of the conjugate-error weights indexed from one through N. -/
theorem sum_twice_successor (N : ℕ) :
    (∑ j : Fin N, 2 * ((j : ℝ) + 1)) = (N : ℝ) * (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.cast_add, Nat.cast_one]
    ring
/-- Subtracting a constant commutes with a nonempty finite average. -/
theorem complex_average_sub_identity {N : ℕ} (hN : 0 < N)
    (z : Fin N → ℂ) (c : ℂ) :
    (N : ℂ)⁻¹ * (∑ j, z j) - c = (N : ℂ)⁻¹ * ∑ j, (z j - c) := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hn]
/-- Linear-in-index coefficient errors average to the exact factor N+1. -/
theorem complex_average_error_le {N : ℕ} (hN : 0 < N) (z : Fin N → ℂ)
    (c : ℂ) (d : ℝ) (hz : ∀ j, ‖z j - c‖ ≤ 2 * ((j : ℝ) + 1) * d) :
    ‖(N : ℂ)⁻¹ * (∑ j, z j) - c‖ ≤ (N + 1) * d := by
  rw [complex_average_sub_identity hN, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, (2 * ((j : ℝ) + 1) * d) :=
      mul_le_mul_of_nonneg_left
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hz j)) (by positivity)
    _ = _ := by
      rw [← Finset.sum_mul, sum_twice_successor]
      have hn : (N : ℝ) ≠ 0 := by positivity
      simp only [mul_assoc, inv_mul_cancel_left₀ hn]
/-- Blueprint G05.1, with the actual regular operators and source displacement. -/
theorem free_coefficient_approx_fixed_le {I : Type*} {g x : FreeGroup I}
    (hg : RootFree g) (hx : x ∉ Subgroup.zpowers g) {ξ : GroupHilbert (FreeGroup I)}
    (hξ : ‖ξ‖ = 1) {N : ℕ} (hN : 0 < N) :
    ‖inner ℂ ξ (leftRegularOperator x ξ)‖ ≤
      2 / Real.sqrt N + (N + 1) * ‖(leftRegularOperator g - 1) ξ‖ := by
  let T := (N : ℂ)⁻¹ • ∑ j : Fin N,
    leftRegularOperator (g ^ (j.val + 1) * x * (g ^ (j.val + 1))⁻¹)
  have hT : ‖T‖ ≤ 2 / Real.sqrt N := by
    simpa only [T, zpow_add, zpow_natCast, zpow_one, zpow_neg, pow_succ] using
      free_conjugate_average_norm_le hg hx hN
  let z : Fin N → ℂ := fun j => inner ℂ ξ
    (leftRegular (g ^ (j.val + 1) * x * (g ^ (j.val + 1))⁻¹) ξ)
  have hz (j : Fin N) : ‖z j - inner ℂ ξ (leftRegular x ξ)‖ ≤
      2 * ((j : ℝ) + 1) * ‖leftRegular g ξ - ξ‖ := by
    simpa only [z, Nat.cast_add, Nat.cast_one, mul_assoc] using
      regular_conjugate_coefficient_sub_le g x hξ (j.val + 1)
  have hav : (N : ℂ)⁻¹ * ∑ j, z j = inner ℂ ξ (T ξ) := by
    simp only [T, z, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
      inner_smul_right, inner_sum]
    rfl
  have hi : ‖inner ℂ ξ (T ξ)‖ ≤ 2 / Real.sqrt N := by
    calc
      _ ≤ ‖ξ‖ * ‖T ξ‖ := norm_inner_le_norm _ _
      _ ≤ ‖T‖ := by simpa only [hξ, one_mul, mul_one] using T.le_opNorm ξ
      _ ≤ _ := hT
  have he := complex_average_error_le hN z (inner ℂ ξ (leftRegular x ξ))
    ‖leftRegular g ξ - ξ‖ hz
  rw [hav] at he
  have ht := norm_le_norm_add_norm_sub (inner ℂ ξ (T ξ)) (inner ℂ ξ (leftRegular x ξ))
  exact ht.trans (add_le_add hi he)
/-- A unit vector fixed by the regular action has zero coefficients off the cyclic subgroup. -/
theorem free_coefficient_fixed_eq_zero {I : Type*} {g x : FreeGroup I}
    (hg : RootFree g) (hx : x ∉ Subgroup.zpowers g) {ξ : GroupHilbert (FreeGroup I)}
    (hξ : ‖ξ‖ = 1) (hfix : leftRegularOperator g ξ = ξ) :
    inner ℂ ξ (leftRegularOperator x ξ) = 0 := by
  have hb (N : ℕ) (hN : 0 < N) :
      ‖inner ℂ ξ (leftRegularOperator x ξ)‖ ≤ 2 / Real.sqrt N := by
    simpa only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, hfix,
      sub_self, norm_zero, mul_zero, add_zero] using free_coefficient_approx_fixed_le hg hx hξ hN
  have ht : Filter.Tendsto (fun N : ℕ => (2 : ℝ) / Real.sqrt N) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto ht
  exact (Filter.eventually_gt_atTop 0).mono fun N hN => hb N hN
end FreeComplements
