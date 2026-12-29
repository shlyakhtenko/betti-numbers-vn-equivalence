import FreeComplements.Operator.ClosedCutoffSqrt

/-! # F02: continuous and polynomial cutoff comparisons -/

namespace FreeComplements
open CStarAbsorption Filter
open scoped Topology

theorem closedCutoffScalar_eventually_comparison (q : ℝ → ℝ) {t c : ℝ}
    (ht : 0 ≤ t) (hc : 0 ≤ c) (hq : ContinuousAt q t)
    (hp : ∀ x, 0 ≤ x → 0 ≤ q x) (hb : ∀ x ∈ Set.Icc 0 t, c ≤ q x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ x, 0 ≤ x → c * closedCutoffScalar j t x ≤ q x + ε := by
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hq ε hε
  have he : ∀ᶠ j : ℕ in atTop, 1 / (j : ℝ) < δ :=
    (tendsto_order.mp tendsto_one_div_atTop_nhds_zero_nat).2 δ hδ
  filter_upwards [he, eventually_ge_atTop 1] with j hj hjpos
  intro x hx
  have hf : c * closedCutoffScalar j t x ≤ c := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (closedCutoffScalar_le_one j t x) hc
  by_cases hxt : x ≤ t
  · exact hf.trans ((hb x ⟨hx, hxt⟩).trans (le_add_of_nonneg_right hε.le))
  · by_cases hxj : t + 1 / (j : ℝ) ≤ x
    · rw [closedCutoffScalar_eq_zero hjpos hxj, mul_zero]
      exact add_nonneg (hp x hx) hε.le
    · have hdist : dist x t < δ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith : 0 ≤ x - t)]
        linarith
      have hclose := hd hdist
      rw [Real.dist_eq] at hclose
      have hqt := hb t ⟨ht, le_rfl⟩
      have hlo := (abs_lt.mp hclose).1
      linarith

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

theorem closedCutoffApprox_eventually_comparison (X : B) (hX : 0 ≤ X) (q : ℝ → ℝ)
    (hq : Continuous q) {t c : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c)
    (hp : ∀ x, 0 ≤ x → 0 ≤ q x) (hb : ∀ x ∈ Set.Icc 0 t, c ≤ q x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, c • closedCutoffApprox X t j ≤ cfc q X + ε • (1 : B) := by
  apply (closedCutoffScalar_eventually_comparison q ht hc hq.continuousAt hp hb hε).mono
  intro j hj
  have hf := closedCutoffScalar_continuous j t
  have h := cfc_mono (a := X)
    (fun x hx => hj x (spectrum_nonneg_of_nonneg hX hx))
    (continuous_const.mul hf).continuousOn (hq.add continuous_const).continuousOn
  rw [cfc_const_mul c (closedCutoffScalar j t) X hf.continuousOn,
    cfc_add X q (fun _ : ℝ => ε) hq.continuousOn continuous_const.continuousOn,
    cfc_const ε X (IsSelfAdjoint.of_nonneg hX), Algebra.algebraMap_eq_smul_one] at h
  exact h

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem closedCutoffLimit_comparison_add_error (X : H →L[ℂ] H) (hX : 0 ≤ X) (q : ℝ → ℝ)
    (hq : Continuous q) {t c : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c)
    (hp : ∀ x, 0 ≤ x → 0 ≤ q x) (hb : ∀ x ∈ Set.Icc 0 t, c ≤ q x)
    {ε : ℝ} (hε : 0 < ε) :
    c • closedCutoffLimit X t ≤ cfc q X + ε • (1 : H →L[ℂ] H) := by
  apply strong_limit_le (fun j => c • closedCutoffApprox X t j) _ _ atTop
    (closedCutoffApprox_eventually_comparison X hX q hq ht hc hp hb hε)
  intro x
  exact ((closedCutoffLimit_spec X t).2.2 x).const_smul c

theorem closedCutoffLimit_comparison (X : H →L[ℂ] H) (hX : 0 ≤ X) (q : ℝ → ℝ)
    (hq : Continuous q) {t c : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c)
    (hp : ∀ x, 0 ≤ x → 0 ≤ q x) (hb : ∀ x ∈ Set.Icc 0 t, c ≤ q x) :
    c • closedCutoffLimit X t ≤ cfc q X := by
  apply le_strong_limit (fun j : ℕ => cfc q X + (1 / ((j : ℝ) + 1)) • 1)
    _ _ atTop
  · exact Eventually.of_forall fun j =>
      closedCutoffLimit_comparison_add_error X hX q hq ht hc hp hb (by positivity)
  · intro x
    simpa only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, zero_smul, add_zero] using
      (tendsto_const_nhds (x := cfc q X x)).add
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul (tendsto_const_nhds (x := x)))

theorem closedCutoffLimit_polynomial_comparison (X : H →L[ℂ] H) (hX : 0 ≤ X)
    (q : Polynomial ℝ) {t c : ℝ} (ht : 0 ≤ t) (hc : 0 < c)
    (hp : ∀ x, 0 ≤ x → 0 ≤ q.eval x) (hb : ∀ x ∈ Set.Icc 0 t, c ≤ q.eval x) :
    c • closedCutoffLimit X t ≤ Polynomial.aeval X q := by
  simpa only [cfc_polynomial q X (IsSelfAdjoint.of_nonneg hX)] using
    closedCutoffLimit_comparison X hX q.eval q.continuous ht hc.le hp hb

end FreeComplements
