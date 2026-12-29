import CStarAbsorption.TailEnvelopeDomination
import CStarAbsorption.RapidCauchySubsequence

/-! Bounded trace-Hilbert Cauchy sequences converge inside the original von Neumann algebra. -/
namespace CStarAbsorption
open Filter
open scoped Topology ComplexOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local instance (V : VonNeumannAlgebra H) :
    IsClosed (V.toStarSubalgebra : Set (H →L[ℂ] H)) := vonNeumann_norm_isClosed V
local instance (V : VonNeumannAlgebra H) : StarOrderedRing V.toStarSubalgebra :=
  vonNeumannStarOrderedRing V

theorem trace_real_smul (V : VonNeumannAlgebra H)
    (τ : FaithfulTracialState V.toStarSubalgebra) (r : ℝ) (a : V.toStarSubalgebra) :
    (τ.positiveMap (r • a)).re = r * (τ.positiveMap a).re := by
  change (τ.positiveMap.toLinearMap (r • a)).re = r * (τ.positiveMap.toLinearMap a).re
  simp only [τ.positiveMap.toLinearMap.map_smul_of_tower, Complex.smul_re, smul_eq_mul]

theorem exists_weighted_traceSquare_subsequence (V : VonNeumannAlgebra H)
    (τ : FaithfulTracialState V.toStarSubalgebra) (x : ℕ → V.toStarSubalgebra)
    (hc : CauchySeq (fun n => traceHilbertInclusion (faithfulTraceOfState τ) (x n))) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ Summable (fun n => (2 : ℝ) ^ (n + 1) *
      (τ.positiveMap (star (x (f (n + 1)) - x (f n)) *
        (x (f (n + 1)) - x (f n)))).re) := by
  obtain ⟨f, hf, hs⟩ := cauchy_exists_weighted_square_summable_subsequence _ hc
  refine ⟨f, hf, ?_⟩
  simpa only [traceSquare_eq_inclusion_norm_sq, map_sub, ← dist_eq_norm] using hs

theorem geometric_subalgebra_increment_square_le (V : VonNeumannAlgebra H)
    (y : ℕ → V.toStarSubalgebra) (n m : ℕ) (hnm : n ≤ m) :
    star (y m - y n) * (y m - y n) ≤
      ∑ k ∈ Finset.Ico n m, (2 : ℝ) ^ (k + 1) •
        (star (y (k + 1) - y k) * (y (k + 1) - y k)) := by
  change (star (y m - y n) * (y m - y n)).val ≤
    (∑ k ∈ Finset.Ico n m, (2 : ℝ) ^ (k + 1) •
      (star (y (k + 1) - y k) * (y (k + 1) - y k))).val
  simpa using geometric_operator_increment_square_le (fun k => (y k).val) n m hnm

theorem weighted_traceSquare_strong_limit_L2 (V : VonNeumannAlgebra H)
    (τ : FaithfulTracialState V.toStarSubalgebra)
    (hnormal : ∀ (T : ℕ → V.toStarSubalgebra) (S : V.toStarSubalgebra),
      (∀ m, 0 ≤ T m) → Monotone T → IsLUB (Set.range T) S →
      Tendsto (fun m => τ.positiveMap (T m)) atTop (𝓝 (τ.positiveMap S)))
    (y : ℕ → V.toStarSubalgebra) (S : V.toStarSubalgebra) (R : ℝ)
    (hR : 0 ≤ R) (hb : ∀ n, ‖y n‖ ≤ R)
    (hs : Summable (fun n => (2 : ℝ) ^ (n + 1) *
      (τ.positiveMap (star (y (n + 1) - y n) * (y (n + 1) - y n))).re))
    (hlim : ∀ ξ, Tendsto (fun m => (y m).val ξ) atTop (𝓝 (S.val ξ))) :
    Tendsto (fun n => traceHilbertInclusion (faithfulTraceOfState τ) (y n)) atTop
      (𝓝 (traceHilbertInclusion (faithfulTraceOfState τ) S)) := by
  refine finite_tail_square_bounds_imply_traceHilbert_convergence V τ hnormal
    (fun k => (2 : ℝ) ^ (k + 1) • (star (y (k + 1) - y k) * (y (k + 1) - y k)))
    ?_ ?_ y S (4 * R ^ 2 + 1) ?_ ?_ ?_ hlim
  · exact fun k => smul_nonneg (by positivity) (star_mul_self_nonneg _)
  · simpa only [trace_real_smul] using hs
  · positivity
  · intro n m _
    nlinarith [norm_sub_le (y m) (y n), hb m, hb n, norm_nonneg (y m - y n)]
  · exact fun n m hnm => (geometric_subalgebra_increment_square_le V y n m hnm).trans
      (le_smul_of_one_le_left
        (Finset.sum_nonneg fun k _ => smul_nonneg (by positivity) (star_mul_self_nonneg _))
        (by nlinarith [sq_nonneg R]))

theorem bounded_traceHilbert_cauchy_exists_limit (V : VonNeumannAlgebra H)
    (τ : FaithfulTracialState V.toStarSubalgebra)
    (hnormal : ∀ (T : ℕ → V.toStarSubalgebra) (S : V.toStarSubalgebra),
      (∀ m, 0 ≤ T m) → Monotone T → IsLUB (Set.range T) S →
      Tendsto (fun m => τ.positiveMap (T m)) atTop (𝓝 (τ.positiveMap S)))
    (x : ℕ → V.toStarSubalgebra) (R : ℝ) (hR : 0 ≤ R) (hb : ∀ n, ‖x n‖ ≤ R)
    (hc : CauchySeq (fun n => traceHilbertInclusion (faithfulTraceOfState τ) (x n))) :
    ∃ S : V.toStarSubalgebra, ‖S‖ ≤ R ∧
      (∀ ξ, Tendsto (fun n => (x n).val ξ) atTop (𝓝 (S.val ξ))) ∧
      Tendsto (fun n => traceHilbertInclusion (faithfulTraceOfState τ) (x n)) atTop
        (𝓝 (traceHilbertInclusion (faithfulTraceOfState τ) S)) := by
  obtain ⟨S, hS, hlim⟩ := bounded_traceHilbert_cauchy_exists_strong_limit V τ hnormal x R hR hb hc
  exact (exists_weighted_traceSquare_subsequence V τ x hc).elim fun f ⟨hf, hs⟩ =>
    ⟨S, hS, hlim, tendsto_nhds_of_cauchySeq_of_subseq hc hf.tendsto_atTop
      (weighted_traceSquare_strong_limit_L2 V τ hnormal (fun n => x (f n)) S R hR
        (fun n => hb (f n)) hs (fun ξ => (hlim ξ).comp hf.tendsto_atTop))⟩
end CStarAbsorption
