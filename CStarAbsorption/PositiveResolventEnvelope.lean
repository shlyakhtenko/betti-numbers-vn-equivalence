import CStarAbsorption.FaithfulTracialState
import Mathlib.Analysis.CStarAlgebra.ApproximateUnit

/-! Positive resolvent envelopes for noncommuting finite families. -/
namespace CStarAbsorption
open NNReal
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

noncomputable def positiveResolventEnvelope (a : B) : B :=
  cfcₙ (fun x : ℝ≥0 => 1 - (1 + x)⁻¹) a

theorem positiveResolventEnvelope_scalar (x : ℝ≥0) :
    1 - (1 + x)⁻¹ = x * (1 + x)⁻¹ := by
  simp [field, tsub_mul]


theorem positiveResolventEnvelope_nonneg (a : B) : 0 ≤ positiveResolventEnvelope a :=
  cfcₙ_nonneg_of_predicate

theorem positiveResolventEnvelope_norm_le (a : B) : ‖positiveResolventEnvelope a‖ ≤ 1 :=
  (norm_cfcₙ_one_sub_one_add_inv_lt_one a).le

theorem positiveResolventEnvelope_mono {a b : B} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a ≤ b) : positiveResolventEnvelope a ≤ positiveResolventEnvelope b :=
  CFC.monotoneOn_one_sub_one_add_inv ha hb hab

theorem positiveResolventEnvelope_scalar_le (x : ℝ≥0) :
    1 - (1 + x)⁻¹ ≤ x := by
  rw [positiveResolventEnvelope_scalar]
  exact mul_le_of_le_one_right (by positivity)
    (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity)))


theorem positiveResolventEnvelope_le (a : B) (ha : 0 ≤ a) :
    positiveResolventEnvelope a ≤ a := by
  simpa only [cfcₙ_id' ℝ≥0 a] using
    (cfcₙ_mono (a := a) (g := fun x : ℝ≥0 => x)
      (fun x _ => positiveResolventEnvelope_scalar_le x)
      (by fun_prop (disch := intro _ _; positivity)))


open scoped ComplexOrder in
theorem positiveResolventEnvelope_sum_trace_le {ι : Type*}
    (τ : FaithfulTracialState B) (a : ι → B) (s : Finset ι)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    τ.positiveMap (positiveResolventEnvelope (∑ i ∈ s, a i)) ≤
      ∑ i ∈ s, τ.positiveMap (a i) := by
  simpa only [map_sum] using
    (show τ.positiveMap.toLinearMap (positiveResolventEnvelope (∑ i ∈ s, a i)) ≤
        τ.positiveMap.toLinearMap (∑ i ∈ s, a i) from
      τ.positiveMap.monotone (positiveResolventEnvelope_le _ (Finset.sum_nonneg ha)))


theorem positiveResolventEnvelope_sum_mono {ι : Type*}
    (a : ι → B) (s t : Finset ι) (hst : s ⊆ t) (ha : ∀ i ∈ t, 0 ≤ a i) :
    positiveResolventEnvelope (∑ i ∈ s, a i) ≤
      positiveResolventEnvelope (∑ i ∈ t, a i) :=
  positiveResolventEnvelope_mono (Finset.sum_nonneg (fun i hi => ha i (hst hi)))
    (Finset.sum_nonneg ha) (Finset.sum_le_sum_of_subset_of_nonneg hst (fun i hi _ => ha i hi))


theorem positiveResolventEnvelope_scalar_lower (x : ℝ≥0) (hx : x ≤ 1) :
    x ≤ 2 * (1 - (1 + x)⁻¹) := by
  rw [positiveResolventEnvelope_scalar, ← mul_assoc, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  calc
    x * (1 + x) ≤ x * (1 + 1) :=
      mul_le_mul_of_nonneg_left (add_le_add (le_refl 1) hx) (by positivity)
    _ = 2 * x := by ring

theorem positiveResolventEnvelope_lower (a : B) (ha : 0 ≤ a) (hn : ‖a‖ ≤ 1) :
    a ≤ positiveResolventEnvelope a + positiveResolventEnvelope a := by
  have hn' : ‖a‖₊ ≤ 1 := by exact_mod_cast hn
  have hf : Continuous (fun x : ℝ≥0 => 1 - (1 + x)⁻¹) :=
    continuous_const.sub ((show Continuous (fun x : ℝ≥0 => 1 + x) from
      continuous_const.add continuous_id).inv₀ (fun x => by positivity))
  exact calc
    a = cfcₙ (fun x : ℝ≥0 => x) a := (cfcₙ_id' ℝ≥0 a ha).symm
    _ ≤ cfcₙ (fun x : ℝ≥0 => (1 - (1 + x)⁻¹) + (1 - (1 + x)⁻¹)) a :=
      cfcₙ_mono (fun x hx => by
        simpa only [two_mul] using positiveResolventEnvelope_scalar_lower x
          ((CStarAlgebra.le_nnnorm_of_mem_quasispectrum hx).trans hn'))
        continuous_id.continuousOn (hf.add hf).continuousOn
    _ = positiveResolventEnvelope a + positiveResolventEnvelope a :=
      cfcₙ_add _ _ a hf.continuousOn (by simp) hf.continuousOn (by simp)


theorem positiveResolventEnvelope_sum_dominates {ι : Type*}
    (a : ι → B) (s : Finset ι) (ha : ∀ j ∈ s, 0 ≤ a j)
    (i : ι) (hi : i ∈ s) (hn : ‖a i‖ ≤ 1) :
    a i ≤ positiveResolventEnvelope (∑ j ∈ s, a j) +
      positiveResolventEnvelope (∑ j ∈ s, a j) := by
  have h := positiveResolventEnvelope_mono (ha i hi) (Finset.sum_nonneg ha)
    (Finset.single_le_sum ha hi)
  exact (positiveResolventEnvelope_lower (a i) (ha i hi) hn).trans (add_le_add h h)

end CStarAbsorption
