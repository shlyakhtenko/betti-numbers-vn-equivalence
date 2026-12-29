import CStarAbsorption.FaithfulMomentNorm
import CStarAbsorption.CyclicMomentNormComparison
import CStarAbsorption.TraceLeftMultiplication

/-! Norm transfer between a faithful tracial algebra and a cyclic operator model. -/
namespace CStarAbsorption
open scoped ComplexOrder Topology
open Filter
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [Nontrivial B]

theorem faithfulState_norm_le_of_moment_bound (φ : FaithfulTracialState B)
    (b : B) (hb : 0 ≤ b) (r : ℝ) (hr : 0 ≤ r)
    (hm : ∀ n : ℕ, (φ.positiveMap (b ^ n)).re ≤ r ^ n) : ‖b‖ ≤ r := by
  by_contra h
  obtain ⟨s, hrs, hsb⟩ := exists_between (lt_of_not_ge h)
  have hs : 0 < s := lt_of_le_of_lt hr hrs
  obtain ⟨c, hc, hlow⟩ := faithfulState_moment_lower_bound φ b hb s hs.le hsb
  have hbound (n : ℕ) : c ≤ (r / s) ^ n := by
    rw [div_pow]
    exact (le_div_iff₀ (pow_pos hs n)).mpr ((hlow n).trans (hm n))
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg hr hs.le) ((div_lt_one hs).mpr hrs)
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hc)).exists
  exact (not_lt_of_ge (hbound n)) hn

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem faithfulState_norm_le_of_operator_moments (φ : FaithfulTracialState B)
    (x : B) (T : H →L[ℂ] H) (Ω : H) (hΩ : ‖Ω‖ = 1)
    (hm : ∀ n : ℕ, φ.positiveMap ((star x * x) ^ n) =
      inner ℂ Ω (((star T * T) ^ n) Ω)) : ‖x‖ ≤ ‖T‖ := by
  haveI : Nontrivial H := ⟨⟨Ω, 0, by intro h; simp [h] at hΩ⟩⟩
  have h := faithfulState_norm_le_of_moment_bound φ (star x * x)
    (star_mul_self_nonneg x) ‖star T * T‖ (norm_nonneg _) (fun n => by
      rw [hm n]
      calc
        _ ≤ ‖inner ℂ Ω (((star T * T) ^ n) Ω)‖ := Complex.re_le_norm _
        _ ≤ ‖Ω‖ * ‖((star T * T) ^ n) Ω‖ := norm_inner_le_norm _ _
        _ ≤ ‖(star T * T) ^ n‖ := by simpa [hΩ] using ((star T * T) ^ n).le_opNorm Ω
        _ ≤ ‖star T * T‖ ^ n := norm_pow_le _ n)
  rw [CStarRing.norm_star_mul_self, CStarRing.norm_star_mul_self] at h
  nlinarith [norm_nonneg x, norm_nonneg T]

variable {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A]

theorem faithful_cyclic_realization_norm (φ : FaithfulTracialState B)
    (f : A →⋆ₐ[ℂ] B) (g : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (Ω : H) (hΩ : ‖Ω‖ = 1)
    (hg : DenseRange (cyclicEvaluation g.toAlgHom Ω))
    (hm : ∀ a, φ.positiveMap (f a) = inner ℂ Ω (g a Ω))
    (a : A) : ‖f a‖ = ‖g a‖ := by
  apply le_antisymm
  · apply faithfulState_norm_le_of_operator_moments φ (f a) (g a) Ω hΩ
    intro n
    simpa only [map_pow, map_mul, map_star] using hm ((star a * a) ^ n)
  · have h := cyclic_square_moments_operator_le g
      ((traceHilbertRepresentation φ).comp f) Ω
      (traceHilbertInclusion (faithfulTraceOfState φ) 1) hg (fun b => by
        change inner ℂ Ω (g (star b * b) Ω) =
          inner ℂ (traceHilbertInclusion (faithfulTraceOfState φ) 1)
            (traceHilbertRepresentation φ (f (star b * b))
              (traceHilbertInclusion (faithfulTraceOfState φ) 1))
        rw [traceHilbertRepresentation_state]
        exact (hm _).symm) a
    simpa only [StarAlgHom.comp_apply, traceHilbertRepresentation_norm] using h

end CStarAbsorption
