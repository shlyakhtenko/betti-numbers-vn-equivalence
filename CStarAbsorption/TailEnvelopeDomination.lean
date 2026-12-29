import CStarAbsorption.PositiveTailEnvelope
import CStarAbsorption.WeightedOperatorSquare
import CStarAbsorption.TraceStrongControl

/-! Finite positive tail bounds identify trace-Hilbert limits of strongly convergent sequences. -/
namespace CStarAbsorption
open Filter
open scoped Topology ComplexOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local instance (V : VonNeumannAlgebra H) :
    IsClosed (V.toStarSubalgebra : Set (H →L[ℂ] H)) := vonNeumann_norm_isClosed V
local instance (V : VonNeumannAlgebra H) : StarOrderedRing V.toStarSubalgebra :=
  vonNeumannStarOrderedRing V

theorem positiveTailEnvelope_dominates_contraction (V : VonNeumannAlgebra H)
    (a : ℕ → V.toStarSubalgebra) (ha : ∀ k, 0 ≤ a k) (n m : ℕ)
    (b : V.toStarSubalgebra) (hb : 0 ≤ b) (hn : ‖b‖ ≤ 1)
    (hdom : b ≤ ∑ k ∈ Finset.Ico n m, a k) :
    b ≤ positiveTailEnvelope V a ha n + positiveTailEnvelope V a ha n := by
  have hf := (positiveResolventEnvelope_mono hb
    (Finset.sum_nonneg fun k _ => ha k) hdom).trans
    ((positiveTailEnvelope_spec V a ha n).1.1 (Set.mem_range_self m))
  exact (positiveResolventEnvelope_lower b hb hn).trans (add_le_add hf hf)

theorem positiveTailEnvelope_dominates_bounded (V : VonNeumannAlgebra H)
    (a : ℕ → V.toStarSubalgebra) (ha : ∀ k, 0 ≤ a k) (n m : ℕ)
    (b : V.toStarSubalgebra) (hb : 0 ≤ b) (c : ℝ) (hc : 0 < c) (hn : ‖b‖ ≤ c)
    (hdom : b ≤ c • ∑ k ∈ Finset.Ico n m, a k) :
    b ≤ c • (positiveTailEnvelope V a ha n + positiveTailEnvelope V a ha n) := by
  have h := positiveTailEnvelope_dominates_contraction V a ha n m (c⁻¹ • b)
    (smul_nonneg (inv_pos.mpr hc).le hb)
    (by simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc),
      inv_mul_le_one₀ hc] using hn)
    ((inv_smul_le_iff_of_pos hc).mpr hdom)
  exact (inv_smul_le_iff_of_pos hc).mp h

theorem strong_limit_starSquare_le_tailEnvelope (V : VonNeumannAlgebra H)
    (a : ℕ → V.toStarSubalgebra) (ha : ∀ k, 0 ≤ a k) (n : ℕ)
    (T : ℕ → V.toStarSubalgebra) (S : V.toStarSubalgebra) (c : ℝ) (hc : 0 < c)
    (hn : ∀ m, n ≤ m → ‖T m‖ ^ 2 ≤ c)
    (hdom : ∀ m, n ≤ m → star (T m) * T m ≤ c • ∑ k ∈ Finset.Ico n m, a k)
    (hlim : ∀ ξ, Tendsto (fun m => (T m).val ξ) atTop (𝓝 (S.val ξ))) :
    star S * S ≤ c • (positiveTailEnvelope V a ha n + positiveTailEnvelope V a ha n) := by
  refine strong_limit_starSquare_le atTop (fun m => (T m).val) S.val
    (c • (positiveTailEnvelope V a ha n + positiveTailEnvelope V a ha n)).val ?_ hlim
  exact (eventually_ge_atTop n).mono fun m hm =>
    positiveTailEnvelope_dominates_bounded V a ha n m (star (T m) * T m)
      (star_mul_self_nonneg _) c hc
      (by simpa only [CStarRing.norm_star_mul_self, ← pow_two] using hn m hm) (hdom m hm)

theorem trace_real_smul_add_self (V : VonNeumannAlgebra H)
    (τ : FaithfulTracialState V.toStarSubalgebra) (c : ℝ) (y : V.toStarSubalgebra) :
    (τ.positiveMap (c • (y + y))).re = c * ((τ.positiveMap y).re + (τ.positiveMap y).re) := by
  change (τ.positiveMap.toLinearMap (c • (y + y))).re =
    c * ((τ.positiveMap.toLinearMap y).re + (τ.positiveMap.toLinearMap y).re)
  simp only [τ.positiveMap.toLinearMap.map_smul_of_tower, map_add, Complex.smul_re,
    Complex.add_re, smul_eq_mul]

theorem tailEnvelope_dominated_traceHilbert_tendsto_zero (V : VonNeumannAlgebra H)
    (τ : FaithfulTracialState V.toStarSubalgebra)
    (hnormal : ∀ (T : ℕ → V.toStarSubalgebra) (S : V.toStarSubalgebra),
      (∀ m, 0 ≤ T m) → Monotone T → IsLUB (Set.range T) S →
      Tendsto (fun m => τ.positiveMap (T m)) atTop (𝓝 (τ.positiveMap S)))
    (a : ℕ → V.toStarSubalgebra) (ha : ∀ k, 0 ≤ a k)
    (hs : Summable (fun k => (τ.positiveMap (a k)).re))
    (z : ℕ → V.toStarSubalgebra) (c : ℝ)
    (hdom : ∀ n, star (z n) * z n ≤
      c • (positiveTailEnvelope V a ha n + positiveTailEnvelope V a ha n)) :
    Tendsto (fun n => traceHilbertInclusion (faithfulTraceOfState τ) (z n)) atTop (𝓝 0) := by
  have hb (n : ℕ) : (τ.positiveMap (star (z n) * z n)).re ≤
      c * ((τ.positiveMap (positiveTailEnvelope V a ha n)).re +
        (τ.positiveMap (positiveTailEnvelope V a ha n)).re) := by
    simpa only [trace_real_smul_add_self] using
      (show (τ.positiveMap (star (z n) * z n)).re ≤
        (τ.positiveMap (c • (positiveTailEnvelope V a ha n +
          positiveTailEnvelope V a ha n))).re from
        (Complex.le_def.mp (τ.positiveMap.monotone (hdom n))).1)
  have hlim := positiveTailEnvelope_trace_tendsto_zero V τ hnormal a ha hs
  have ht : Tendsto (fun n => (τ.positiveMap (star (z n) * z n)).re) atTop (𝓝 0) :=
    squeeze_zero (fun n => (Complex.nonneg_iff.mp
      (τ.positiveMap.map_nonneg (star_mul_self_nonneg (z n)))).1) hb
      (by simpa only [add_zero, mul_zero] using (hlim.add hlim).const_mul c)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by
    simpa only [Function.comp_def, traceSquare_eq_inclusion_norm_sq,
      Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp ht)

theorem finite_tail_square_bounds_imply_traceHilbert_convergence (V : VonNeumannAlgebra H)
    (τ : FaithfulTracialState V.toStarSubalgebra)
    (hnormal : ∀ (T : ℕ → V.toStarSubalgebra) (S : V.toStarSubalgebra),
      (∀ m, 0 ≤ T m) → Monotone T → IsLUB (Set.range T) S →
      Tendsto (fun m => τ.positiveMap (T m)) atTop (𝓝 (τ.positiveMap S)))
    (a : ℕ → V.toStarSubalgebra) (ha : ∀ k, 0 ≤ a k)
    (hs : Summable (fun k => (τ.positiveMap (a k)).re))
    (y : ℕ → V.toStarSubalgebra) (S : V.toStarSubalgebra) (c : ℝ) (hc : 0 < c)
    (hn : ∀ n m, n ≤ m → ‖y m - y n‖ ^ 2 ≤ c)
    (hdom : ∀ n m, n ≤ m → star (y m - y n) * (y m - y n) ≤
      c • ∑ k ∈ Finset.Ico n m, a k)
    (hlim : ∀ ξ, Tendsto (fun m => (y m).val ξ) atTop (𝓝 (S.val ξ))) :
    Tendsto (fun n => traceHilbertInclusion (faithfulTraceOfState τ) (y n)) atTop
      (𝓝 (traceHilbertInclusion (faithfulTraceOfState τ) S)) := by
  have hd (n : ℕ) : star (S - y n) * (S - y n) ≤
      c • (positiveTailEnvelope V a ha n + positiveTailEnvelope V a ha n) :=
    strong_limit_starSquare_le_tailEnvelope V a ha n (fun m => y m - y n) (S - y n)
      c hc (hn n) (hdom n) (fun ξ => by
        simpa only [ContinuousLinearMap.sub_apply] using
          (hlim ξ).sub (tendsto_const_nhds (x := (y n).val ξ)))
  have hz := tailEnvelope_dominated_traceHilbert_tendsto_zero V τ hnormal a ha hs
    (fun n => S - y n) c hd
  simpa only [map_sub, sub_sub_cancel, sub_zero] using
    (tendsto_const_nhds (x := traceHilbertInclusion (faithfulTraceOfState τ) S)).sub hz
end CStarAbsorption
