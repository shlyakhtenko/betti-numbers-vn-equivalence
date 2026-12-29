import CStarAbsorption.DerivativeInsertions

/-! # Zero divergence of the actual algebraic extension derivation -/
namespace CStarAbsorption
open LinearAlgebra

variable (A : Type) [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]

noncomputable def extensionFactorRange (i : Bool) : Subalgebra ℂ (AlgebraicExtension A) :=
  (FreeProduct.ι ℂ (ExtensionFactor A) i).range

theorem extensionCoefficient_mem_factorRange (a : A) :
    extensionCoefficient A a ∈ extensionFactorRange A false := ⟨a, rfl⟩

theorem extensionPolynomial_mem_factorRange (p : Polynomial ℂ) :
    extensionPolynomial A p ∈ extensionFactorRange A true := ⟨p, rfl⟩

theorem extensionVariable_mem_factorRange :
    extensionVariable A ∈ extensionFactorRange A true := ⟨Polynomial.X, rfl⟩

omit [StarRing A] [StarModule ℂ A] in
theorem extensionFactorRange_adjoin_top :
    Algebra.adjoin ℂ {a | ∃ i, a ∈ extensionFactorRange A i} = ⊤ := by
  apply freeProduct_subalgebra_eq_top (ExtensionFactor A)
  intro i a
  exact Algebra.subset_adjoin ⟨i, a, rfl⟩

theorem extensionPolynomial_aeval_apply (p : Polynomial ℂ) :
    Polynomial.aeval (extensionVariable A) p = extensionPolynomial A p :=
  DFunLike.congr_fun (extensionPolynomial_aeval A) p

theorem extensionDerivation_mem_insertionSpan (φ : AlgebraicExtension A →ₗ[ℂ] ℂ)
    (δ : CoarseDerivation A) (ξ : A) (hz : φ (extensionVariable A) = 0)
    (hξ : φ (extensionCoefficient A ξ) = 0) (i : Bool) (a : AlgebraicExtension A)
    (ha : a ∈ extensionFactorRange A i) :
    extensionDerivation A δ ξ a ∈ factorInsertionSpan (extensionFactorRange A) φ i := by
  cases i with
  | false =>
    change ∃ b : A, extensionCoefficient A b = a at ha
    obtain ⟨b, rfl⟩ := ha
    rw [extensionDerivation_coefficient]
    exact coarseSandwich_mem_insertionSpan (extensionFactorRange A) φ false
      (extensionCoefficient A) (extensionCoefficient_mem_factorRange A)
      (extensionVariable A) (extensionVariable_mem_factorRange A) hz _
  | true =>
    change ∃ p : Polynomial ℂ, extensionPolynomial A p = a at ha
    obtain ⟨p, rfl⟩ := ha
    rw [extensionDerivation_polynomial]
    exact polynomial_derivative_mem_insertionSpan (extensionFactorRange A) φ true
      (extensionVariable A) (extensionCoefficient A ξ) (extensionVariable_star A)
      (extensionVariable_mem_factorRange A) (extensionCoefficient_mem_factorRange A ξ) hξ p

variable (φ : AlgebraicExtension A →ₗ[ℂ] ℂ)
  (hf : FreeFactorFamily (extensionFactorRange A) φ) (hφ : φ 1 = 1)
  (htr : ∀ a b, φ (a * b) = φ (b * a)) (δ : CoarseDerivation A) (ξ : A)
  (hz : φ (extensionVariable A) = 0)
  (hrec : ∀ n : ℕ, φ (extensionVariable A ^ (n + 1)) =
    ∑ r ∈ Finset.range n, φ (extensionVariable A ^ r) *
      φ (extensionVariable A ^ (n - 1 - r)))
  (hξ : IsCoarseConjugateVariable A (φ.comp (extensionCoefficient A).toLinearMap) δ ξ)
include hf hφ htr hz hrec hξ

theorem extensionDerivation_one_block (b : A) (p : Polynomial ℂ)
    (hb : φ (extensionCoefficient A b) = 0) (hp : φ (extensionPolynomial A p) = 0) :
    φ (extensionDerivation A δ ξ (extensionCoefficient A b * extensionPolynomial A p)) = 0 := by
  have h := one_block_divergence_cancel (extensionFactorRange A) φ hf hφ htr
    (show false ≠ true by decide) (extensionCoefficient A) (extensionCoefficient_mem_factorRange A)
    (extensionVariable A) (extensionVariable_star A) (extensionVariable_mem_factorRange A)
    hz hrec δ ξ hξ b hb p (by simpa only [extensionPolynomial_aeval_apply] using hp)
  rw [extensionDerivation_leibniz, extensionDerivation_coefficient,
    extensionDerivation_polynomial, add_comm]
  simpa only [extensionPolynomial_aeval_apply] using h

theorem extensionDerivation_two_factor (i : Bool) (a b : AlgebraicExtension A)
    (ha : a ∈ extensionFactorRange A i) (hb : b ∈ extensionFactorRange A (!i))
    (hca : φ a = 0) (hcb : φ b = 0) : φ (extensionDerivation A δ ξ (a * b)) = 0 := by
  cases i with
  | false =>
    change ∃ u : A, extensionCoefficient A u = a at ha
    change ∃ p : Polynomial ℂ, extensionPolynomial A p = b at hb
    obtain ⟨u, rfl⟩ := ha
    obtain ⟨p, rfl⟩ := hb
    exact extensionDerivation_one_block A φ hf hφ htr δ ξ hz hrec hξ u p hca hcb
  | true =>
    change ∃ p : Polynomial ℂ, extensionPolynomial A p = a at ha
    change ∃ u : A, extensionCoefficient A u = b at hb
    obtain ⟨p, rfl⟩ := ha
    obtain ⟨u, rfl⟩ := hb
    rw [extensionDivergence_cyclic φ htr δ ξ (extensionPolynomial A p) (extensionCoefficient A u)]
    exact extensionDerivation_one_block A φ hf hφ htr δ ξ hz hrec hξ u p hcb hca

theorem abstractExtension_zero_divergence (x : AlgebraicExtension A) :
    φ (extensionDerivation A δ ξ x) = 0 := by
  have hm : φ (extensionCoefficient A ξ) = 0 :=
    coarseConjugateVariable_mean_zero A _ δ ξ hξ
  apply freeDerivation_zero_divergence (extensionFactorRange A) φ hf hφ htr
    (extensionDerivation A δ ξ) (extensionDerivation_leibniz A δ ξ)
    (extensionDerivation_mem_insertionSpan A φ δ ξ hz hm)
    (extensionDerivation_two_factor A φ hf hφ htr δ ξ hz hrec hξ)
  rw [extensionFactorRange_adjoin_top]
  trivial

end CStarAbsorption
