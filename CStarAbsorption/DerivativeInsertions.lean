import CStarAbsorption.DivergenceCriterion
import CStarAbsorption.PolynomialDivergence

/-! # The prescribed derivatives lie in the insertion spans -/
namespace CStarAbsorption

variable {O B : Type*} [Ring O] [Algebra ℂ O]

theorem factorInsertionSpan_generator (S : Bool → Subalgebra ℂ O) (φ : O →ₗ[ℂ] ℂ)
    (i : Bool) (u s v : O) (hu : u ∈ S i) (hv : v ∈ S i)
    (hs : s ∈ S (!i)) (hcs : φ s = 0) : u * s * v ∈ factorInsertionSpan S φ i :=
  Submodule.subset_span ⟨u, s, v, hu, hv, hs, hcs, rfl⟩

variable [StarRing O] [Ring B] [Algebra ℂ B] [StarRing B]
open scoped TensorProduct

theorem coarseSandwich_mem_insertionSpan (S : Bool → Subalgebra ℂ O) (φ : O →ₗ[ℂ] ℂ)
    (i : Bool) (ρ : B →⋆ₐ[ℂ] O) (hρ : ∀ b, ρ b ∈ S i)
    (z : O) (hz : z ∈ S (!i)) (hcz : φ z = 0) (U : CoarseTensor B) :
    coarseSandwich ρ z U ∈ factorInsertionSpan S φ i := by
  induction U using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact (factorInsertionSpan S φ i).zero_mem
  | tmul a b =>
    change coarseSandwich ρ z (a ⊗ₜ[ℂ] MulOpposite.op (MulOpposite.unop b)) ∈ _
    rw [coarseSandwich_tmul]
    exact factorInsertionSpan_generator S φ i _ _ _ (hρ a) (hρ _) hz hcz
  | add U V hU hV => rw [map_add]; exact (factorInsertionSpan S φ i).add_mem hU hV

variable [StarModule ℂ O]

theorem polynomial_derivative_power_mem_insertionSpan
    (S : Bool → Subalgebra ℂ O) (φ : O →ₗ[ℂ] ℂ) (i : Bool)
    (z ξ : O) (hz : star z = z) (hzmem : z ∈ S i) (hξmem : ξ ∈ S (!i))
    (hξ : φ ξ = 0) (n : ℕ) :
    polynomialJetDerivative z ξ (Polynomial.X ^ n) ∈ factorInsertionSpan S φ i := by
  rw [polynomialJetDerivative_pow z ξ hz]
  exact (factorInsertionSpan S φ i).neg_mem ((factorInsertionSpan S φ i).sum_mem
    (fun r _ => factorInsertionSpan_generator S φ i _ _ _
      ((S i).pow_mem hzmem _) ((S i).pow_mem hzmem _) hξmem hξ))

theorem polynomial_derivative_mem_insertionSpan
    (S : Bool → Subalgebra ℂ O) (φ : O →ₗ[ℂ] ℂ) (i : Bool)
    (z ξ : O) (hz : star z = z) (hzmem : z ∈ S i) (hξmem : ξ ∈ S (!i))
    (hξ : φ ξ = 0) (p : Polynomial ℂ) :
    polynomialJetDerivative z ξ p ∈ factorInsertionSpan S φ i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact (factorInsertionSpan S φ i).add_mem hp hq
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, map_smul]
    exact (factorInsertionSpan S φ i).smul_mem c
      (polynomial_derivative_power_mem_insertionSpan S φ i z ξ hz hzmem hξmem hξ n)

end CStarAbsorption
