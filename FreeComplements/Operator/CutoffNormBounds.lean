import FreeComplements.Operator.ClosedCutoffBounds
import FreeComplements.Operator.OperatorModulus

/-! # P07: exact cutoff norm bounds and separation for operator products -/

namespace FreeComplements
open CStarAbsorption
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem closedCutoffLimit_mul_norm_le (X : H →L[ℂ] H) (hX : 0 ≤ X)
    {t : ℝ} (ht : 0 ≤ t) : ‖X * closedCutoffLimit X t‖ ≤ t := by
  have hp := Commute.mul_nonneg hX (closedCutoffLimit_spec X t).1
    (closedCutoffLimit_commute X t).symm
  have hb := CStarAlgebra.norm_le_norm_of_nonneg_of_le hp (closedCutoffLimit_mul_upper X hX t)
  calc
    ‖X * closedCutoffLimit X t‖ ≤ ‖t • closedCutoffLimit X t‖ := hb
    _ = t * ‖closedCutoffLimit X t‖ := by rw [norm_smul, Real.norm_of_nonneg ht]
    _ ≤ t := by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (closedCutoffLimit_norm_le_one X t) ht

theorem closedCutoffLimit_norm_apply_le (X : H →L[ℂ] H) (hX : 0 ≤ X)
    {t : ℝ} (ht : 0 ≤ t) (x : H) (hx : closedCutoffLimit X t x = x) :
    ‖X x‖ ≤ t * ‖x‖ := by
  calc
    ‖X x‖ = ‖(X * closedCutoffLimit X t) x‖ := by
      rw [ContinuousLinearMap.mul_apply, hx]
    _ ≤ ‖X * closedCutoffLimit X t‖ * ‖x‖ := (X * closedCutoffLimit X t).le_opNorm x
    _ ≤ t * ‖x‖ := mul_le_mul_of_nonneg_right
      (closedCutoffLimit_mul_norm_le X hX ht) (norm_nonneg x)

theorem closedCutoffLimit_complement_norm_apply_le (X : H →L[ℂ] H) (hX : 0 ≤ X)
    {t : ℝ} (ht : 0 ≤ t) (x : H) (hx : closedCutoffLimit X t x = 0) :
    t * ‖x‖ ≤ ‖X x‖ := by
  have hb := operator_quadraticForm_mono _ _ (closedCutoffLimit_complement_lower X hX ht) x
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply, hx, sub_zero] at hb
  rw [inner_smul_left_eq_smul, Complex.smul_re, smul_eq_mul] at hb
  have hi : (inner ℂ x x).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  rw [hi] at hb
  have hc := hb.trans ((Complex.re_le_norm _).trans (norm_inner_le_norm (X x) x))
  by_cases hx0 : x = 0
  · simp [hx0]
  · apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hx0)).mp
    simpa only [pow_two, mul_assoc] using hc

theorem operatorModulus_cutoff_norm_apply_le (T : H →L[ℂ] H)
    {t : ℝ} (ht : 0 ≤ t) (x : H) (hx : closedCutoffLimit (operatorModulus T) t x = x) :
    ‖T x‖ ≤ t * ‖x‖ := by
  rw [← operatorModulus_norm_apply T x]
  exact closedCutoffLimit_norm_apply_le _ (operatorModulus_nonneg T) ht x hx

theorem operatorModulus_complement_norm_apply_le (T : H →L[ℂ] H)
    {t : ℝ} (ht : 0 ≤ t) (x : H) (hx : closedCutoffLimit (operatorModulus T) t x = 0) :
    t * ‖x‖ ≤ ‖T x‖ := by
  rw [← operatorModulus_norm_apply T x]
  exact closedCutoffLimit_complement_norm_apply_le _ (operatorModulus_nonneg T) ht x hx

theorem operator_product_norm_lower_of_cutoff_zero (C D : H →L[ℂ] H)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : H)
    (hD : closedCutoffLimit (operatorModulus D) s x = 0)
    (hC : closedCutoffLimit (operatorModulus C) t (D x) = 0) :
    (s * t) * ‖x‖ ≤ ‖(C * D) x‖ := by
  calc
    (s * t) * ‖x‖ = t * (s * ‖x‖) := by ring
    _ ≤ t * ‖D x‖ := mul_le_mul_of_nonneg_left
      (operatorModulus_complement_norm_apply_le D hs x hD) ht
    _ ≤ ‖C (D x)‖ := operatorModulus_complement_norm_apply_le C ht (D x) hC

theorem operator_product_cutoff_disjoint (C D : H →L[ℂ] H)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (P : Submodule ℂ H)
    (hD : ∀ x ∈ P, closedCutoffLimit (operatorModulus D) s x = 0)
    (hC : ∀ x ∈ P, closedCutoffLimit (operatorModulus C) t (D x) = 0) :
    Disjoint P (closedCutoffLimit (operatorModulus (C * D)) (s * t / 2)).range := by
  apply Submodule.disjoint_def.mpr
  intro x hx hq
  have hfix : closedCutoffLimit (operatorModulus (C * D)) (s * t / 2) x = x := by
    obtain ⟨y, rfl⟩ := hq
    exact congrArg (fun A : H →L[ℂ] H => A y)
      (closedCutoffLimit_sq _ (operatorModulus_nonneg (C * D)) _)
  have hlo := operator_product_norm_lower_of_cutoff_zero C D hs.le ht.le x
    (hD x hx) (hC x hx)
  have hup := operatorModulus_cutoff_norm_apply_le (C * D)
    (show 0 ≤ s * t / 2 by positivity) x hfix
  apply norm_eq_zero.mp
  have hst : 0 < s * t := mul_pos hs ht
  have hb : (s * t) * ‖x‖ ≤ 0 := by linarith
  have hn : ‖x‖ ≤ 0 :=
    (mul_le_mul_iff_right₀ hst).mp (by simpa only [mul_zero] using hb)
  exact le_antisymm hn (norm_nonneg x)
end FreeComplements
