import CStarAbsorption.PositiveDominationStrong
import CStarAbsorption.BoundedStrongCompleteness

/-! Bounded trace-Hilbert Cauchy sequences have strong limits in the original algebra. -/
namespace CStarAbsorption
open Filter
open scoped Topology ComplexOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local instance (V : VonNeumannAlgebra H) :
    IsClosed (V.toStarSubalgebra : Set (H →L[ℂ] H)) := vonNeumann_norm_isClosed V
local instance (V : VonNeumannAlgebra H) : StarOrderedRing V.toStarSubalgebra :=
  vonNeumannStarOrderedRing V

theorem contraction_small_traceSquare_strong (V : VonNeumannAlgebra H)
    (τ : FaithfulTracialState V.toStarSubalgebra)
    (hnormal : ∀ (T : ℕ → V.toStarSubalgebra) (S : V.toStarSubalgebra),
      (∀ m, 0 ≤ T m) → Monotone T → IsLUB (Set.range T) S →
      Tendsto (fun m => τ.positiveMap (T m)) atTop (𝓝 (τ.positiveMap S)))
    (ξ : H) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : V.toStarSubalgebra, ‖x‖ ≤ 1 →
      (τ.positiveMap (star x * x)).re < δ → ‖x.val ξ‖ < ε := by
  obtain ⟨δ, hδ, hs⟩ := positiveContraction_small_trace_strong V τ hnormal ξ
    (ε ^ 2 / (‖ξ‖ + 1)) (div_pos (sq_pos_of_pos hε) (by positivity))
  refine ⟨δ, hδ, fun x hx ht => ?_⟩
  have hb := hs (star x * x) (star_mul_self_nonneg x)
    (by simpa only [CStarRing.norm_star_mul_self, one_mul] using
      mul_le_mul hx hx (norm_nonneg x) zero_le_one) ht
  have he : (inner ℂ ((star x * x).val ξ) ξ).re = ‖x.val ξ‖ ^ 2 := by
    change (inner ℂ ((star x.val * x.val) ξ) ξ).re = ‖x.val ξ‖ ^ 2
    simpa only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left] using inner_self_eq_norm_sq (𝕜 := ℂ) (x.val ξ)
  have hcs := (Complex.re_le_norm (inner ℂ ((star x * x).val ξ) ξ)).trans
    (norm_inner_le_norm ((star x * x).val ξ) ξ)
  nlinarith [(lt_div_iff₀ (show 0 < ‖ξ‖ + 1 by positivity)).mp hb,
    norm_nonneg ((star x * x).val ξ), norm_nonneg (x.val ξ)]

theorem traceSquare_real_smul (V : VonNeumannAlgebra H)
    (τ : FaithfulTracialState V.toStarSubalgebra) (r : ℝ) (x : V.toStarSubalgebra) :
    (τ.positiveMap (star (r • x) * (r • x))).re =
      r ^ 2 * (τ.positiveMap (star x * x)).re := by
  change (τ.positiveMap.toLinearMap (star (r • x) * (r • x))).re =
    r ^ 2 * (τ.positiveMap.toLinearMap (star x * x)).re
  simp only [star_smul, star_trivial, smul_mul_assoc, mul_smul_comm, smul_smul,
    τ.positiveMap.toLinearMap.map_smul_of_tower, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, pow_two]

theorem bounded_small_traceSquare_strong (V : VonNeumannAlgebra H)
    (τ : FaithfulTracialState V.toStarSubalgebra)
    (hnormal : ∀ (T : ℕ → V.toStarSubalgebra) (S : V.toStarSubalgebra),
      (∀ m, 0 ≤ T m) → Monotone T → IsLUB (Set.range T) S →
      Tendsto (fun m => τ.positiveMap (T m)) atTop (𝓝 (τ.positiveMap S)))
    (R : ℝ) (hR : 0 < R) (ξ : H) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : V.toStarSubalgebra, ‖x‖ ≤ R →
      (τ.positiveMap (star x * x)).re < δ → ‖x.val ξ‖ < ε := by
  obtain ⟨δ, hδ, hs⟩ := contraction_small_traceSquare_strong V τ hnormal (R • ξ) ε hε
  refine ⟨δ * R ^ 2, mul_pos hδ (sq_pos_of_pos hR), fun x hx ht => ?_⟩
  have hh := hs (R⁻¹ • x)
    (by simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR),
      inv_mul_le_one₀ hR] using hx)
    (by simpa only [traceSquare_real_smul, inv_pow,
      inv_mul_lt_iff₀ (sq_pos_of_pos hR), mul_comm] using ht)
  change ‖R⁻¹ • x.val (R • ξ)‖ < ε at hh
  simpa only [ContinuousLinearMap.map_smul_of_tower, smul_smul,
    inv_mul_cancel₀ hR.ne', one_smul] using hh

theorem traceSquare_eq_inclusion_norm_sq (V : VonNeumannAlgebra H)
    (τ : FaithfulTracialState V.toStarSubalgebra) (x : V.toStarSubalgebra) :
    (τ.positiveMap (star x * x)).re =
      ‖traceHilbertInclusion (faithfulTraceOfState τ) x‖ ^ 2 := by
  exact (congrArg Complex.re
    (traceHilbertInclusion_inner (faithfulTraceOfState τ) x x)).symm.trans
      (inner_self_eq_norm_sq (𝕜 := ℂ) (traceHilbertInclusion (faithfulTraceOfState τ) x))

theorem bounded_traceHilbert_cauchy_strong (V : VonNeumannAlgebra H)
    (τ : FaithfulTracialState V.toStarSubalgebra)
    (hnormal : ∀ (T : ℕ → V.toStarSubalgebra) (S : V.toStarSubalgebra),
      (∀ m, 0 ≤ T m) → Monotone T → IsLUB (Set.range T) S →
      Tendsto (fun m => τ.positiveMap (T m)) atTop (𝓝 (τ.positiveMap S)))
    (x : ℕ → V.toStarSubalgebra) (R : ℝ) (hR : 0 ≤ R) (hb : ∀ n, ‖x n‖ ≤ R)
    (hc : CauchySeq (fun n => traceHilbertInclusion (faithfulTraceOfState τ) (x n))) :
    ∀ ξ, CauchySeq (fun n => (x n).val ξ) := by
  intro ξ
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hs⟩ := bounded_small_traceSquare_strong V τ hnormal (2 * R + 1)
    (by positivity) ξ ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc (Real.sqrt δ) (Real.sqrt_pos.mpr hδ)
  refine ⟨N, fun n hn m hm => ?_⟩
  have hd : ‖x n - x m‖ ≤ 2 * R + 1 :=
    (norm_sub_le (x n) (x m)).trans (by linarith [hb n, hb m])
  have ht : (τ.positiveMap (star (x n - x m) * (x n - x m))).re < δ := by
    simpa only [traceSquare_eq_inclusion_norm_sq, map_sub, ← dist_eq_norm,
      Real.sq_sqrt hδ.le] using
      (sq_lt_sq₀ dist_nonneg (Real.sqrt_nonneg δ)).mpr (hN n hn m hm)
  simpa only [dist_eq_norm] using hs (x n - x m) hd ht

theorem bounded_traceHilbert_cauchy_exists_strong_limit (V : VonNeumannAlgebra H)
    (τ : FaithfulTracialState V.toStarSubalgebra)
    (hnormal : ∀ (T : ℕ → V.toStarSubalgebra) (S : V.toStarSubalgebra),
      (∀ m, 0 ≤ T m) → Monotone T → IsLUB (Set.range T) S →
      Tendsto (fun m => τ.positiveMap (T m)) atTop (𝓝 (τ.positiveMap S)))
    (x : ℕ → V.toStarSubalgebra) (R : ℝ) (hR : 0 ≤ R) (hb : ∀ n, ‖x n‖ ≤ R)
    (hc : CauchySeq (fun n => traceHilbertInclusion (faithfulTraceOfState τ) (x n))) :
    ∃ S : V.toStarSubalgebra, ‖S‖ ≤ R ∧
      ∀ ξ, Tendsto (fun n => (x n).val ξ) atTop (𝓝 (S.val ξ)) := by
  obtain ⟨S, hS, hlim⟩ := boundedOperators_exists_strong_limit (fun ξ : H => ξ)
    denseRange_id (fun n => (x n).val) R hR hb
    (bounded_traceHilbert_cauchy_strong V τ hnormal x R hR hb hc)
  exact ⟨⟨S, vonNeumann_strong_limit_mem V (fun n => (x n).val) S atTop
    (fun n => (x n).property) hlim⟩, hS, hlim⟩
end CStarAbsorption
