import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Explicit Neumann series from a positive C*-algebra gap

The scale `‖L‖ + μ + 1` gives a strictly positive rate strictly below one.
The series is an actual two-sided inverse, without an invertibility premise.
This supplies the analytic series step of blueprint G11; finite propagation
and real finite-support approximation are separate obligations.
-/

namespace FreeComplements

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

noncomputable def gapNeumannStep (L : A) (Λ : ℝ) : A := 1 - Λ⁻¹ • L

noncomputable def gapNeumannScale (L : A) (μ : ℝ) : ℝ := ‖L‖ + μ + 1

noncomputable def gapNeumannRate (L : A) (μ : ℝ) : ℝ := 1 - μ / gapNeumannScale L μ

theorem gapNeumannStep_nonneg (L : A) {Λ : ℝ} (hΛ : 0 < Λ)
    (hL : 0 ≤ L) (hbound : ‖L‖ ≤ Λ) : 0 ≤ gapNeumannStep L Λ := by
  have hu : L ≤ Λ • (1 : A) := by
    simpa only [Algebra.algebraMap_eq_smul_one] using
      (CStarAlgebra.norm_le_iff_le_algebraMap L hΛ.le hL).mp hbound
  have hs := smul_le_smul_of_nonneg_left hu (inv_nonneg.mpr hΛ.le)
  exact sub_nonneg.mpr (by simpa only [smul_smul, inv_mul_cancel₀ hΛ.ne', one_smul] using hs)

theorem gapNeumannStep_le (L : A) {Λ μ : ℝ} (hΛ : 0 < Λ)
    (hgap : μ • (1 : A) ≤ L) : gapNeumannStep L Λ ≤ (1 - μ / Λ) • (1 : A) := by
  have hs := sub_le_sub_left
    (smul_le_smul_of_nonneg_left hgap (inv_nonneg.mpr hΛ.le)) (1 : A)
  simpa only [gapNeumannStep, sub_smul, one_smul, smul_smul, div_eq_mul_inv,
    mul_comm Λ⁻¹ μ] using hs

omit [PartialOrder A] [StarOrderedRing A] in
theorem gapNeumannScale_bounds (L : A) {μ : ℝ} (hμ : 0 < μ) :
    0 < gapNeumannScale L μ ∧ ‖L‖ < gapNeumannScale L μ ∧
      μ < gapNeumannScale L μ := by
  dsimp [gapNeumannScale]
  constructor <;> first | constructor <;> linarith [norm_nonneg L] | linarith [norm_nonneg L]

omit [PartialOrder A] [StarOrderedRing A] in
theorem gapNeumannRate_bounds (L : A) {μ : ℝ} (hμ : 0 < μ) :
    0 < gapNeumannRate L μ ∧ gapNeumannRate L μ < 1 := by
  have hΛ := gapNeumannScale_bounds L hμ
  exact ⟨sub_pos.mpr ((div_lt_one hΛ.1).mpr hΛ.2.2),
    sub_lt_self _ (div_pos hμ hΛ.1)⟩

theorem gapNeumannStep_norm_le (L : A) {μ : ℝ} (hμ : 0 < μ)
    (hgap : μ • (1 : A) ≤ L) :
    ‖gapNeumannStep L (gapNeumannScale L μ)‖ ≤ gapNeumannRate L μ := by
  have hL : 0 ≤ L := (smul_nonneg hμ.le (zero_le_one : (0 : A) ≤ 1)).trans hgap
  apply (CStarAlgebra.norm_le_iff_le_algebraMap _ (gapNeumannRate_bounds L hμ).1.le
    (gapNeumannStep_nonneg L (gapNeumannScale_bounds L hμ).1 hL
      (gapNeumannScale_bounds L hμ).2.1.le)).mpr
  simpa only [Algebra.algebraMap_eq_smul_one, gapNeumannRate] using
    gapNeumannStep_le L (gapNeumannScale_bounds L hμ).1 hgap

theorem gapNeumannStep_pow_norm_le (L : A) {μ : ℝ} (hμ : 0 < μ)
    (hgap : μ • (1 : A) ≤ L) (ν : ℕ) :
    ‖gapNeumannStep L (gapNeumannScale L μ) ^ ν‖ ≤ gapNeumannRate L μ ^ ν := by
  rcases subsingleton_or_nontrivial A with h | h
  · letI subsingletonA : Subsingleton A := h
    simpa only [Subsingleton.elim (gapNeumannStep L (gapNeumannScale L μ) ^ ν) (0 : A),
      norm_zero] using pow_nonneg (gapNeumannRate_bounds L hμ).1.le ν
  · letI nontrivialA : Nontrivial A := h
    exact (norm_pow_le _ _).trans
      (pow_le_pow_left₀ (norm_nonneg _) (gapNeumannStep_norm_le L hμ hgap) ν)

noncomputable def gapNeumannInverse (L : A) (μ : ℝ) : A :=
  (gapNeumannScale L μ)⁻¹ • ∑' ν : ℕ, gapNeumannStep L (gapNeumannScale L μ) ^ ν

theorem gapNeumannInverse_mul (L : A) {μ : ℝ} (hμ : 0 < μ)
    (hgap : μ • (1 : A) ≤ L) : gapNeumannInverse L μ * L = 1 := by
  simpa only [gapNeumannInverse, gapNeumannStep, sub_sub_cancel, smul_mul_assoc,
    mul_smul_comm] using geom_series_mul_neg (gapNeumannStep L (gapNeumannScale L μ))
      ((gapNeumannStep_norm_le L hμ hgap).trans_lt (gapNeumannRate_bounds L hμ).2)

theorem mul_gapNeumannInverse (L : A) {μ : ℝ} (hμ : 0 < μ)
    (hgap : μ • (1 : A) ≤ L) : L * gapNeumannInverse L μ = 1 := by
  simpa only [gapNeumannInverse, gapNeumannStep, sub_sub_cancel, smul_mul_assoc,
    mul_smul_comm] using mul_neg_geom_series (gapNeumannStep L (gapNeumannScale L μ))
      ((gapNeumannStep_norm_le L hμ hgap).trans_lt (gapNeumannRate_bounds L hμ).2)

theorem gapNeumannInverse_hasSum (L : A) {μ : ℝ} (hμ : 0 < μ)
    (hgap : μ • (1 : A) ≤ L) :
    HasSum (fun ν : ℕ ↦ (gapNeumannScale L μ)⁻¹ •
      gapNeumannStep L (gapNeumannScale L μ) ^ ν) (gapNeumannInverse L μ) := by
  exact (summable_geometric_of_norm_lt_one
    ((gapNeumannStep_norm_le L hμ hgap).trans_lt
      (gapNeumannRate_bounds L hμ).2)).hasSum.const_smul ((gapNeumannScale L μ)⁻¹)

theorem gapNeumannInverse_eq (L B : A) {μ : ℝ} (hμ : 0 < μ)
    (hgap : μ • (1 : A) ≤ L) (hLB : L * B = 1) : gapNeumannInverse L μ = B := by
  exact left_inv_eq_right_inv (gapNeumannInverse_mul L hμ hgap) hLB

end FreeComplements
