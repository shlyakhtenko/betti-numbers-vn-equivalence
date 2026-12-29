import CStarAbsorption.PolynomialStar

/-! # The algebraic extension by a selfadjoint polynomial generator -/
namespace CStarAbsorption
open LinearAlgebra

variable (A : Type) [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]

def ExtensionFactor : Bool → Type
  | false => A
  | true => Polynomial ℂ

noncomputable abbrev extensionFactorRing : (i : Bool) → Ring (ExtensionFactor A i)
  | false => inferInstanceAs (Ring A)
  | true => inferInstanceAs (Ring (Polynomial ℂ))
attribute [instance] extensionFactorRing

noncomputable abbrev extensionFactorAlgebra : (i : Bool) → Algebra ℂ (ExtensionFactor A i)
  | false => inferInstanceAs (Algebra ℂ A)
  | true => inferInstanceAs (Algebra ℂ (Polynomial ℂ))
attribute [instance] extensionFactorAlgebra

noncomputable abbrev extensionFactorStarRing : (i : Bool) → StarRing (ExtensionFactor A i)
  | false => inferInstanceAs (StarRing A)
  | true => inferInstanceAs (StarRing (Polynomial ℂ))
attribute [instance] extensionFactorStarRing

noncomputable abbrev extensionFactorStarModule : (i : Bool) → StarModule ℂ (ExtensionFactor A i)
  | false => inferInstanceAs (StarModule ℂ A)
  | true => inferInstanceAs (StarModule ℂ (Polynomial ℂ))
attribute [instance] extensionFactorStarModule

abbrev AlgebraicExtension := FreeProduct ℂ (ExtensionFactor A)

noncomputable def extensionCoefficient : A →⋆ₐ[ℂ] AlgebraicExtension A :=
  freeProductFactorStarHom (ExtensionFactor A) false

noncomputable def extensionPolynomial : Polynomial ℂ →⋆ₐ[ℂ] AlgebraicExtension A :=
  freeProductFactorStarHom (ExtensionFactor A) true

noncomputable def extensionVariable : AlgebraicExtension A := extensionPolynomial A Polynomial.X

theorem extensionVariable_star : star (extensionVariable A) = extensionVariable A := by
  rw [extensionVariable, ← map_star, complexPolynomial_star_X]

theorem extensionPolynomial_aeval : Polynomial.aeval (extensionVariable A) =
    (extensionPolynomial A).toAlgHom := by
  apply Polynomial.algHom_ext
  exact Polynomial.aeval_X _

noncomputable def extensionFactorDerivative (δ : CoarseDerivation A) (ξ : A) :
    (i : Bool) → ExtensionFactor A i →ₗ[ℂ] AlgebraicExtension A
  | false => sandwichDerivation (extensionCoefficient A) (extensionVariable A) δ
  | true => polynomialJetDerivative (extensionVariable A) (extensionCoefficient A ξ)

theorem extensionFactorDerivative_leibniz (δ : CoarseDerivation A) (ξ : A)
    (i : Bool) (a b : ExtensionFactor A i) :
    extensionFactorDerivative A δ ξ i (a * b) =
      FreeProduct.ι ℂ (ExtensionFactor A) i a * extensionFactorDerivative A δ ξ i b +
      extensionFactorDerivative A δ ξ i a * FreeProduct.ι ℂ (ExtensionFactor A) i b := by
  cases i
  · exact sandwichDerivation_leibniz (extensionCoefficient A) (extensionVariable A) δ a b
  · have h := polynomialJetDerivative_leibniz (extensionVariable A) (extensionCoefficient A ξ) a b
    rw [extensionPolynomial_aeval] at h
    exact h

noncomputable def extensionDerivation (δ : CoarseDerivation A) (ξ : A) :
    AlgebraicExtension A →ₗ[ℂ] AlgebraicExtension A :=
  freeProductDerivation (ExtensionFactor A) (fun i => FreeProduct.ι ℂ (ExtensionFactor A) i)
    (extensionFactorDerivative A δ ξ) (extensionFactorDerivative_leibniz A δ ξ)

omit [StarRing A] [StarModule ℂ A] in
theorem extensionCanonicalLift_identity :
    FreeProduct.lift ℂ (ExtensionFactor A) (fun {i} => FreeProduct.ι ℂ (ExtensionFactor A) i) =
      AlgHom.id ℂ (AlgebraicExtension A) :=
  (FreeProduct.lift_unique ℂ (ExtensionFactor A)
    (fun {i} => FreeProduct.ι ℂ (ExtensionFactor A) i)
    (AlgHom.id ℂ (AlgebraicExtension A)) (fun _ => rfl)).symm

theorem extensionDerivation_leibniz (δ : CoarseDerivation A) (ξ : A)
    (a b : AlgebraicExtension A) :
    extensionDerivation A δ ξ (a * b) = a * extensionDerivation A δ ξ b +
      extensionDerivation A δ ξ a * b := by
  have h := freeProductDerivation_leibniz (ExtensionFactor A)
    (fun i => FreeProduct.ι ℂ (ExtensionFactor A) i)
    (extensionFactorDerivative A δ ξ) (extensionFactorDerivative_leibniz A δ ξ) a b
  rw [extensionCanonicalLift_identity] at h
  exact h

theorem extensionDerivation_coefficient (δ : CoarseDerivation A) (ξ a : A) :
    extensionDerivation A δ ξ (extensionCoefficient A a) =
      coarseSandwich (extensionCoefficient A) (extensionVariable A) (δ.toLinearMap a) :=
  freeProductDerivation_factor (ExtensionFactor A)
    (fun i => FreeProduct.ι ℂ (ExtensionFactor A) i)
    (extensionFactorDerivative A δ ξ) (extensionFactorDerivative_leibniz A δ ξ) false a

theorem extensionDerivation_polynomial (δ : CoarseDerivation A) (ξ : A)
    (p : Polynomial ℂ) :
    extensionDerivation A δ ξ (extensionPolynomial A p) =
      polynomialJetDerivative (extensionVariable A) (extensionCoefficient A ξ) p :=
  freeProductDerivation_factor (ExtensionFactor A)
    (fun i => FreeProduct.ι ℂ (ExtensionFactor A) i)
    (extensionFactorDerivative A δ ξ) (extensionFactorDerivative_leibniz A δ ξ) true p

theorem extensionDerivation_variable (δ : CoarseDerivation A) (ξ : A) :
    extensionDerivation A δ ξ (extensionVariable A) = -extensionCoefficient A ξ := by
  have h := freeProductDerivation_factor (ExtensionFactor A)
    (fun i => FreeProduct.ι ℂ (ExtensionFactor A) i)
    (extensionFactorDerivative A δ ξ) (extensionFactorDerivative_leibniz A δ ξ) true Polynomial.X
  exact h.trans (polynomialJetDerivative_X _ _)

theorem extensionDerivation_star (δ : CoarseDerivation A) (ξ : A)
    (hδ : coarseDerivationIsReal A δ) (hξ : star ξ = ξ) (a : AlgebraicExtension A) :
    extensionDerivation A δ ξ (star a) = star (extensionDerivation A δ ξ a) := by
  apply freeProductDerivation_star (ExtensionFactor A)
    (fun i => freeProductFactorStarHom (ExtensionFactor A) i)
    (extensionFactorDerivative A δ ξ) (extensionFactorDerivative_leibniz A δ ξ)
  intro i b
  cases i
  · exact sandwichDerivation_star (extensionCoefficient A) (extensionVariable A)
      (extensionVariable_star A) δ hδ b
  · apply polynomialJetDerivative_star (extensionVariable A) (extensionCoefficient A ξ)
      (extensionVariable_star A)
    rw [← map_star, hξ]

end CStarAbsorption
