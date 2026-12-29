import CStarAbsorption.CAAPIsomorphism

/-! The nearby-isomorphism conditions in Proposition 1.2. -/
namespace CStarAbsorption
variable {B : Type*} [CStarAlgebra B]

/-- Arbitrarily close trace-preserving surjective isomorphisms fixing Q. -/
def RelativeNormIsomorphismApprox (τ : B → ℂ) (A Q : StarSubalgebra ℂ B) : Prop :=
  ∀ (F : Set B), F.Finite → F ⊆ A → ∀ ε : ℝ, 0 < ε →
    ∃ Φ : A ≃⋆ₐ[ℂ] B,
      (∀ x : A, τ (Φ x) = τ x) ∧
      (∀ x : A, (x : B) ∈ Q → Φ x = (x : B)) ∧
      (∀ x : A, (x : B) ∈ F → ‖Φ x - (x : B)‖ < ε)

/-- The same condition with arbitrarily small unitary implementation on E. -/
def RelativeNormIsomorphismApproxWithImplementation (τ : B → ℂ)
    (A Q E : StarSubalgebra ℂ B) : Prop :=
  ∀ (F : Set B), F.Finite → F ⊆ A → ∀ ε κ : ℝ, 0 < ε → 0 < κ →
    ∃ Φ : A ≃⋆ₐ[ℂ] B, ∃ U : B,
      (∀ x : A, τ (Φ x) = τ x) ∧
      (∀ x : A, (x : B) ∈ Q → Φ x = (x : B)) ∧
      (∀ x : A, (x : B) ∈ F → ‖Φ x - (x : B)‖ < ε) ∧
      star U * U = 1 ∧ U * star U = 1 ∧ ‖U - 1‖ < κ ∧
      (∀ x : A, (x : B) ∈ E → Φ x = U * (x : B) * star U)

theorem relativeNormCAAP_nearbyIsomorphisms [TopologicalSpace.SeparableSpace B]
    (τ : B → ℂ) (hτ : Continuous τ) (A Q : StarSubalgebra ℂ B)
    [IsClosed (A : Set B)] (h : RelativeNormCAAP τ A Q) :
    RelativeNormIsomorphismApprox τ A Q :=
  relativeNormCAAP_nearby_isomorphism τ hτ A Q h

theorem relativeNormCAAPWithImplementation_nearbyIsomorphisms
    [TopologicalSpace.SeparableSpace B]
    (τ : B → ℂ) (hτ : Continuous τ) (A Q E : StarSubalgebra ℂ B)
    [IsClosed (A : Set B)] (h : RelativeNormCAAPWithImplementation τ A Q E) :
    RelativeNormIsomorphismApproxWithImplementation τ A Q E :=
  relativeNormCAAPWithImplementation_nearby_isomorphism τ hτ A Q E h

end CStarAbsorption
