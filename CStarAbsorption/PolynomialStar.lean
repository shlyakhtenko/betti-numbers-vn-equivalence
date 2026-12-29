import CStarAbsorption.FreeProductStar

/-! # Conjugation of polynomial coefficients and the polynomial factor derivation -/
namespace CStarAbsorption

noncomputable abbrev complexPolynomialStarRing : StarRing (Polynomial ℂ) where
  star p := p.map (starRingEnd ℂ)
  star_involutive p := by
    ext n
    simp
  star_mul p q := by simp [mul_comm]
  star_add p q := by simp
attribute [instance] complexPolynomialStarRing

theorem complexPolynomial_star_C (c : ℂ) : star (Polynomial.C c) = Polynomial.C (star c) :=
  Polynomial.map_C _

theorem complexPolynomial_star_X : star (Polynomial.X : Polynomial ℂ) = Polynomial.X :=
  Polynomial.map_X _

noncomputable abbrev complexPolynomialStarModule : StarModule ℂ (Polynomial ℂ) where
  star_smul c p := by
    change Polynomial.map (starRingEnd ℂ) (c • p) = star c • Polynomial.map (starRingEnd ℂ) p
    ext n
    simp [Polynomial.coeff_smul]
attribute [instance] complexPolynomialStarModule

variable {O : Type*} [Ring O] [Algebra ℂ O] [StarRing O] [StarModule ℂ O]

theorem polynomial_aeval_star (z : O) (hz : star z = z) (p : Polynomial ℂ) :
    Polynomial.aeval z (star p) = star (Polynomial.aeval z p) := by
  induction p using Polynomial.induction_on with
  | C c => simp [complexPolynomial_star_C, Algebra.algebraMap_eq_smul_one, star_smul]
  | add p q hp hq => simp only [star_add, map_add, hp, hq]
  | monomial n c hp =>
    rw [pow_succ, ← mul_assoc]
    rw [star_mul (Polynomial.C c * Polynomial.X ^ n : Polynomial ℂ) Polynomial.X, complexPolynomial_star_X]
    calc
      _ = z * star (Polynomial.aeval z (Polynomial.C c * Polynomial.X ^ n)) := by
        rw [map_mul, Polynomial.aeval_X, hp]
      _ = _ := by simp only [map_mul, star_mul, Polynomial.aeval_X, hz]

noncomputable def polynomialAevalStarHom (z : O) (hz : star z = z) : Polynomial ℂ →⋆ₐ[ℂ] O :=
  { Polynomial.aeval z with map_star' := polynomial_aeval_star z hz }

omit [StarRing O] [StarModule ℂ O] in
theorem polynomialJetDerivative_C (z ξ : O) (c : ℂ) :
    polynomialJetDerivative z ξ (Polynomial.C c) = 0 := by
  change (polynomialJet z ξ (Polynomial.C c)).snd = 0
  simp [polynomialJet, TrivSqZeroExt.algebraMap_eq_inl']

theorem polynomialJetDerivative_star (z ξ : O) (hz : star z = z) (hξ : star ξ = ξ)
    (p : Polynomial ℂ) : polynomialJetDerivative z ξ (star p) =
      star (polynomialJetDerivative z ξ p) := by
  induction p using Polynomial.induction_on with
  | C c => rw [complexPolynomial_star_C, polynomialJetDerivative_C,
      polynomialJetDerivative_C, star_zero]
  | add p q hp hq => simp only [star_add, map_add, hp, hq]
  | monomial n c hp =>
    rw [pow_succ, ← mul_assoc]
    rw [star_mul (Polynomial.C c * Polynomial.X ^ n : Polynomial ℂ) Polynomial.X, complexPolynomial_star_X]
    calc
      _ = z * star (polynomialJetDerivative z ξ (Polynomial.C c * Polynomial.X ^ n)) +
          (-ξ) * star (Polynomial.aeval z (Polynomial.C c * Polynomial.X ^ n)) := by
        rw [polynomialJetDerivative_leibniz, Polynomial.aeval_X, hp,
          polynomialJetDerivative_X, polynomial_aeval_star z hz]
      _ = _ := by
        rw [polynomialJetDerivative_leibniz z ξ
          (Polynomial.C c * Polynomial.X ^ n) Polynomial.X]
        simp only [star_add, star_mul, polynomialJetDerivative_X,
          star_neg, hξ, Polynomial.aeval_X, hz]
        exact add_comm _ _

end CStarAbsorption
