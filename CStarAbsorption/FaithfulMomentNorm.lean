import CStarAbsorption.MomentCutoff
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Faithful-state detection of norm from moments -/
namespace CStarAbsorption
open scoped ComplexOrder Topology
open Filter
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Nontrivial B]

theorem faithfulState_moment_upper_bound (φ : FaithfulTracialState B)
    (a : B) (ha : 0 ≤ a) (n : ℕ) : (φ.positiveMap (a ^ n)).re ≤ ‖a‖ ^ n := by
  calc
    _ ≤ ‖φ.positiveMap (a ^ n)‖ := Complex.re_le_norm _
    _ ≤ ‖φ.positiveMap 1‖ * ‖a ^ n‖ :=
      φ.positiveMap.norm_apply_le_of_nonneg _ (CStarAlgebra.pow_nonneg ha n)
    _ ≤ ‖a‖ ^ n := by simpa only [φ.normalized, norm_one, one_mul] using norm_pow_le a n

theorem faithfulState_norm_le_of_moments_le (φ : FaithfulTracialState B)
    (a b : B) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hm : ∀ n : ℕ, (φ.positiveMap (b ^ n)).re ≤ (φ.positiveMap (a ^ n)).re) :
    ‖b‖ ≤ ‖a‖ := by
  by_contra h
  obtain ⟨r, har, hrb⟩ := exists_between (lt_of_not_ge h)
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg a) har
  obtain ⟨c, hc, hlow⟩ := faithfulState_moment_lower_bound φ b hb r hr.le hrb
  have hbound (n : ℕ) : c ≤ (‖a‖ / r) ^ n := by
    rw [div_pow]
    apply (le_div_iff₀ (pow_pos hr n)).mpr
    exact (hlow n).trans ((hm n).trans (faithfulState_moment_upper_bound φ a ha n))
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg (norm_nonneg a) hr.le) ((div_lt_one hr).mpr har)
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hc)).exists
  exact (not_lt_of_ge (hbound n)) hn

theorem faithfulState_positive_norm_eq_of_moments (φ : FaithfulTracialState B)
    (a b : B) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hm : ∀ n : ℕ, φ.positiveMap (a ^ n) = φ.positiveMap (b ^ n)) : ‖a‖ = ‖b‖ := by
  apply le_antisymm
  · exact faithfulState_norm_le_of_moments_le φ b a hb ha
      (fun n => le_of_eq (congrArg Complex.re (hm n)))
  · exact faithfulState_norm_le_of_moments_le φ a b ha hb
      (fun n => le_of_eq (congrArg Complex.re (hm n).symm))

theorem faithfulState_norm_eq_of_square_moments (φ : FaithfulTracialState B)
    (x y : B) (hm : ∀ n : ℕ,
      φ.positiveMap ((star x * x) ^ n) = φ.positiveMap ((star y * y) ^ n)) : ‖x‖ = ‖y‖ := by
  have h := faithfulState_positive_norm_eq_of_moments φ (star x * x) (star y * y)
    (star_mul_self_nonneg x) (star_mul_self_nonneg y) hm
  rw [CStarRing.norm_star_mul_self, CStarRing.norm_star_mul_self] at h
  nlinarith [norm_nonneg x, norm_nonneg y]

end CStarAbsorption
