import CStarAbsorption.IteratedLeibniz
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Exponential coefficients and diagonal regrouping -/
namespace CStarAbsorption
open Finset

theorem exponential_coefficient_convolution (z w : ℂ) (n : ℕ) :
    ∑ ij ∈ antidiagonal n, (z ^ ij.1 / (ij.1.factorial : ℂ)) *
      (w ^ ij.2 / (ij.2.factorial : ℂ)) = (z + w) ^ n / (n.factorial : ℂ) := by
  rw [(Commute.all z w).add_pow', sum_div]
  apply sum_congr rfl
  intro ij hij
  have hn := mem_antidiagonal.mp hij
  have h := exponential_binomial_coefficient 1 ij.1 ij.2
  simp only [one_pow] at h
  rw [← hn]
  simp only [nsmul_eq_mul]
  calc
    _ = z ^ ij.1 * w ^ ij.2 *
        ((1 / (ij.1.factorial : ℂ)) * (1 / (ij.2.factorial : ℂ))) := by ring
    _ = _ := by rw [← h]; ring

theorem summable_pair_of_antidiagonal_nonneg (f : ℕ × ℕ → ℝ)
    (hf : ∀ p, 0 ≤ f p)
    (h : Summable (fun n => ∑ p ∈ antidiagonal n, f p)) : Summable f := by
  rw [← (sigmaAntidiagonalEquivProd : (Σ n : ℕ, ↥(antidiagonal n)) ≃ ℕ × ℕ).summable_iff]
  change Summable (fun x : Σ n : ℕ, ↥(antidiagonal n) => f x.2)
  apply (summable_sigma_of_nonneg (f := fun x : Σ n : ℕ, ↥(antidiagonal n) => f x.2) (fun x => hf x.2)).mpr
  refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
  simpa only [tsum_fintype, sum_coe_sort] using h

theorem tsum_pair_eq_antidiagonal {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (f : ℕ × ℕ → E) (h : Summable f) :
    ∑' p, f p = ∑' n, ∑ p ∈ antidiagonal n, f p := by
  conv_rhs => congr; ext; rw [← sum_finset_coe, ← tsum_fintype (L := .unconditional _)]
  rw [← (sigmaAntidiagonalEquivProd : (Σ n : ℕ, ↥(antidiagonal n)) ≃ ℕ × ℕ).tsum_eq f]
  exact ((sigmaAntidiagonalEquivProd : (Σ n : ℕ, ↥(antidiagonal n)) ≃ ℕ × ℕ).summable_iff.mpr h).tsum_sigma

theorem exponential_coefficient_convolution_real (r s : ℝ) (n : ℕ) :
    ∑ ij ∈ antidiagonal n, (r ^ ij.1 / (ij.1.factorial : ℝ)) *
      (s ^ ij.2 / (ij.2.factorial : ℝ)) = (r + s) ^ n / (n.factorial : ℝ) := by
  exact_mod_cast exponential_coefficient_convolution (r : ℂ) (s : ℂ) n

theorem exponential_double_norm_summable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (u : ℕ → E) (z w : ℂ)
    (h : Summable (fun n => (‖z‖ + ‖w‖) ^ n / (n.factorial : ℝ) * ‖u n‖)) :
    Summable (fun p : ℕ × ℕ => ‖((z ^ p.1 / (p.1.factorial : ℂ)) *
      (w ^ p.2 / (p.2.factorial : ℂ))) • u (p.1 + p.2)‖) := by
  apply summable_pair_of_antidiagonal_nonneg _ (fun _ => norm_nonneg _)
  convert h using 1
  ext n
  simp only [norm_smul, norm_mul, norm_div, norm_pow, Complex.norm_natCast]
  calc
    _ = ∑ p ∈ antidiagonal n,
        (‖z‖ ^ p.1 / (p.1.factorial : ℝ)) *
          (‖w‖ ^ p.2 / (p.2.factorial : ℝ)) * ‖u n‖ := by
      apply sum_congr rfl
      intro p hp
      rw [mem_antidiagonal.mp hp]
    _ = _ := by rw [← sum_mul, exponential_coefficient_convolution_real]

theorem exponential_double_tsum {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (u : ℕ → E) (z w : ℂ)
    (h : Summable (fun n => (‖z‖ + ‖w‖) ^ n / (n.factorial : ℝ) * ‖u n‖)) :
    (∑' p : ℕ × ℕ, ((z ^ p.1 / (p.1.factorial : ℂ)) *
      (w ^ p.2 / (p.2.factorial : ℂ))) • u (p.1 + p.2)) =
      ∑' n : ℕ, ((z + w) ^ n / (n.factorial : ℂ)) • u n := by
  rw [tsum_pair_eq_antidiagonal _ (exponential_double_norm_summable u z w h).of_norm]
  apply tsum_congr
  intro n
  calc
    _ = ∑ p ∈ antidiagonal n, ((z ^ p.1 / (p.1.factorial : ℂ)) *
        (w ^ p.2 / (p.2.factorial : ℂ))) • u n := by
      apply sum_congr rfl
      intro p hp
      rw [mem_antidiagonal.mp hp]
    _ = _ := by rw [← sum_smul, exponential_coefficient_convolution]

end CStarAbsorption
