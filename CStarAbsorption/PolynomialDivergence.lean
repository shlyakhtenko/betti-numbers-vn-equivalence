import CStarAbsorption.FreeCenteredMoments
import CStarAbsorption.PolynomialStar
import CStarAbsorption.ConcreteExtensionEvaluation
import CStarAbsorption.SemicircularMoments

/-! # The polynomial-factor trace calculation for zero divergence -/
namespace CStarAbsorption

variable {O : Type*} [Ring O] [Algebra ℂ O] [StarRing O] [StarModule ℂ O]

theorem polynomialJetDerivative_pow (z ξ : O) (hz : star z = z) (n : ℕ) :
    polynomialJetDerivative z ξ (Polynomial.X ^ n) =
      -(∑ r ∈ Finset.range n, z ^ r * ξ * z ^ (n - 1 - r)) := by
  have h := representedDerivation_pow_negative (polynomialAevalStarHom z hz)
    (polynomialJetDerivative z ξ) (polynomialJetDerivative_leibniz z ξ)
    Polynomial.X ξ (polynomialJetDerivative_X z ξ) n
  change polynomialJetDerivative z ξ (Polynomial.X ^ n) =
    -(∑ r ∈ Finset.range n, (Polynomial.aeval z Polynomial.X) ^ r * ξ *
      (Polynomial.aeval z Polynomial.X) ^ (n - 1 - r)) at h
  simpa only [Polynomial.aeval_X] using h

variable {I : Type*} (S : I → Subalgebra ℂ O) (φ : O →ₗ[ℂ] ℂ)
  (hf : FreeFactorFamily S φ) (hφ : φ 1 = 1)
  (htr : ∀ a b, φ (a * b) = φ (b * a))
include hf hφ htr

theorem polynomial_derivative_power_trace {i j : I} (hij : i ≠ j) (z ξ b : O)
    (hz : star z = z) (hzmem : z ∈ S j) (hξmem : ξ ∈ S i) (hbmem : b ∈ S i)
    (hξ : φ ξ = 0) (hb : φ b = 0)
    (hrec : ∀ n : ℕ, φ (z ^ (n + 1)) =
      ∑ r ∈ Finset.range n, φ (z ^ r) * φ (z ^ (n - 1 - r))) (n : ℕ) :
    φ (b * polynomialJetDerivative z ξ (Polynomial.X ^ n)) =
      -(φ (b * ξ) * φ (z ^ (n + 1))) := by
  have ht (r : ℕ) : φ (b * (z ^ r * ξ * z ^ (n - 1 - r))) =
      φ (b * ξ) * (φ (z ^ r) * φ (z ^ (n - 1 - r))) := by
    simpa only [mul_assoc] using free_four_centered_endpoints S φ hf hφ htr hij
      hbmem ((S j).pow_mem hzmem r) hξmem ((S j).pow_mem hzmem _) hb hξ
  rw [polynomialJetDerivative_pow z ξ hz, mul_neg, map_neg, Finset.mul_sum, map_sum]
  simp_rw [ht]
  rw [← Finset.mul_sum, ← hrec]

theorem polynomial_derivative_trace {i j : I} (hij : i ≠ j) (z ξ b : O)
    (hz : star z = z) (hzmem : z ∈ S j) (hξmem : ξ ∈ S i) (hbmem : b ∈ S i)
    (hξ : φ ξ = 0) (hb : φ b = 0)
    (hrec : ∀ n : ℕ, φ (z ^ (n + 1)) =
      ∑ r ∈ Finset.range n, φ (z ^ r) * φ (z ^ (n - 1 - r))) (p : Polynomial ℂ) :
    φ (b * polynomialJetDerivative z ξ p) = -(φ (b * ξ) * φ (z * Polynomial.aeval z p)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, mul_add, hp, hq, neg_add_rev]
    ring
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul]
    rw [map_smul, mul_smul_comm, map_smul,
      polynomial_derivative_power_trace S φ hf hφ htr hij z ξ b hz hzmem hξmem hbmem hξ hb hrec]
    simp only [map_smul, map_pow, Polynomial.aeval_X, mul_smul_comm, smul_eq_mul,
      ← pow_succ', mul_neg]
    ring

omit hf hφ htr [StarRing O] [StarModule ℂ O] in
theorem polynomial_aeval_mem_factor {j : I} (z : O) (hz : z ∈ S j) (p : Polynomial ℂ) :
    Polynomial.aeval z p ∈ S j := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact (S j).add_mem hp hq
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    exact (S j).mul_mem ((S j).algebraMap_mem c) ((S j).pow_mem hz n)

variable {B : Type*} [Ring B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B]

omit [StarModule ℂ B] in
theorem one_block_divergence_cancel {i j : I} (hij : i ≠ j)
    (ρ : B →⋆ₐ[ℂ] O) (hρ : ∀ b, ρ b ∈ S i) (z : O) (hz : star z = z)
    (hzmem : z ∈ S j) (hcz : φ z = 0)
    (hrec : ∀ n : ℕ, φ (z ^ (n + 1)) =
      ∑ r ∈ Finset.range n, φ (z ^ r) * φ (z ^ (n - 1 - r)))
    (δ : CoarseDerivation B) (ξ : B)
    (hξ : IsCoarseConjugateVariable B (φ.comp ρ.toLinearMap) δ ξ)
    (b : B) (hb : φ (ρ b) = 0) (p : Polynomial ℂ) (hp : φ (Polynomial.aeval z p) = 0) :
    φ (coarseSandwich ρ z (δ.toLinearMap b) * Polynomial.aeval z p +
      ρ b * polynomialJetDerivative z (ρ ξ) p) = 0 := by
  have hmean : φ (ρ ξ) = 0 := coarseConjugateVariable_mean_zero B _ δ ξ hξ
  have hc := hξ.2 b
  change φ (ρ (ξ * b)) = _ at hc
  rw [map_mul ρ, htr (ρ ξ) (ρ b)] at hc
  rw [map_add,
    free_sandwich_centered_test S φ hf hφ htr hij ρ hρ z (Polynomial.aeval z p)
      hzmem (polynomial_aeval_mem_factor S z hzmem p) hcz hp,
    polynomial_derivative_trace S φ hf hφ htr hij z (ρ ξ) (ρ b) hz hzmem (hρ ξ) (hρ b)
      hmean hb hrec, ← hc, add_neg_cancel]

omit hf hφ htr in
theorem concreteSemicircular_moment (G : Type) [Group G] (n : ℕ) :
    extensionState G (concreteSemicircular G ^ n) = semicircularMoment G n := rfl

omit hf hφ htr in
theorem concreteSemicircular_moment_recurrence (G : Type) [Group G] (n : ℕ) :
    extensionState G (concreteSemicircular G ^ (n + 1)) =
      ∑ r ∈ Finset.range n, extensionState G (concreteSemicircular G ^ r) *
        extensionState G (concreteSemicircular G ^ (n - 1 - r)) := by
  simp only [concreteSemicircular_moment]
  cases n with
  | zero => simp only [Nat.zero_add, semicircularMoment_one, Finset.range_zero, Finset.sum_empty]
  | succ n =>
    simpa only [Nat.add_sub_cancel] using semicircularMoment_convolution G n

end CStarAbsorption
