import CStarAbsorption.FreeProductDerivation
import Mathlib.LinearAlgebra.Isomorphisms

/-! # Descent from zero divergence and a faithful represented functional -/
namespace CStarAbsorption

variable {A B : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
  [Ring B] [Algebra ℂ B] [StarRing B]

/-- Faithful square detection and zero divergence force invariance of the representation kernel. -/
theorem divergence_kernel_invariant (ρ : A →⋆ₐ[ℂ] B) (τ : B →ₗ[ℂ] ℂ)
    (hfaith : ∀ b, τ (star b * b) = 0 → b = 0)
    (D : A →ₗ[ℂ] A) (hmul : ∀ a b, D (a * b) = a * D b + D a * b)
    (hstar : ∀ a, D (star a) = star (D a))
    (hdiv : ∀ a, τ (ρ (D a)) = 0) (a : A) (ha : ρ a = 0) : ρ (D a) = 0 := by
  apply hfaith
  have h := hdiv (star a * D a)
  rw [hmul, hstar, map_add, map_mul, map_mul, map_star, map_star, ha,
    star_zero, zero_mul, zero_add] at h
  exact h

theorem divergence_representatives (ρ : A →⋆ₐ[ℂ] B) (τ : B →ₗ[ℂ] ℂ)
    (hfaith : ∀ b, τ (star b * b) = 0 → b = 0)
    (D : A →ₗ[ℂ] A) (hmul : ∀ a b, D (a * b) = a * D b + D a * b)
    (hstar : ∀ a, D (star a) = star (D a))
    (hdiv : ∀ a, τ (ρ (D a)) = 0) (a b : A) (hab : ρ a = ρ b) :
    ρ (D a) = ρ (D b) := by
  have hzero : ρ (a - b) = 0 := by rw [map_sub, hab, sub_self]
  have h := divergence_kernel_invariant ρ τ hfaith D hmul hstar hdiv (a - b) hzero
  simpa only [map_sub, sub_eq_zero] using h

noncomputable def representedDescent (ρ : A →⋆ₐ[ℂ] B) (hρ : Function.Surjective ρ)
    (D : A →ₗ[ℂ] A) (hk : ∀ a, ρ a = 0 → ρ (D a) = 0) : B →ₗ[ℂ] B :=
  ((LinearMap.ker ρ.toLinearMap).liftQ (ρ.toLinearMap.comp D)
    (fun a ha => hk a ha)).comp (ρ.toLinearMap.quotKerEquivOfSurjective hρ).symm.toLinearMap

theorem representedDescent_apply (ρ : A →⋆ₐ[ℂ] B) (hρ : Function.Surjective ρ)
    (D : A →ₗ[ℂ] A) (hk : ∀ a, ρ a = 0 → ρ (D a) = 0) (a : A) :
    representedDescent ρ hρ D hk (ρ a) = ρ (D a) := by
  change (LinearMap.ker ρ.toLinearMap).liftQ (ρ.toLinearMap.comp D) (fun a ha => hk a ha)
    ((ρ.toLinearMap.quotKerEquivOfSurjective hρ).symm (ρ.toLinearMap a)) = _
  rw [LinearMap.quotKerEquivOfSurjective_symm_apply]
  rfl

theorem representedDescent_leibniz (ρ : A →⋆ₐ[ℂ] B) (hρ : Function.Surjective ρ)
    (D : A →ₗ[ℂ] A) (hk : ∀ a, ρ a = 0 → ρ (D a) = 0)
    (hmul : ∀ a b, D (a * b) = a * D b + D a * b) (x y : B) :
    representedDescent ρ hρ D hk (x * y) =
      x * representedDescent ρ hρ D hk y + representedDescent ρ hρ D hk x * y := by
  obtain ⟨a, rfl⟩ := hρ x
  obtain ⟨b, rfl⟩ := hρ y
  rw [← map_mul, representedDescent_apply, hmul, map_add, map_mul, map_mul,
    representedDescent_apply, representedDescent_apply]

theorem representedDescent_star (ρ : A →⋆ₐ[ℂ] B) (hρ : Function.Surjective ρ)
    (D : A →ₗ[ℂ] A) (hk : ∀ a, ρ a = 0 → ρ (D a) = 0)
    (hstar : ∀ a, D (star a) = star (D a)) (x : B) :
    representedDescent ρ hρ D hk (star x) = star (representedDescent ρ hρ D hk x) := by
  obtain ⟨a, rfl⟩ := hρ x
  rw [← map_star, representedDescent_apply, hstar, map_star, representedDescent_apply]

theorem representedDescent_divergence (ρ : A →⋆ₐ[ℂ] B) (hρ : Function.Surjective ρ)
    (D : A →ₗ[ℂ] A) (hk : ∀ a, ρ a = 0 → ρ (D a) = 0)
    (τ : B →ₗ[ℂ] ℂ) (hdiv : ∀ a, τ (ρ (D a)) = 0) (x : B) :
    τ (representedDescent ρ hρ D hk x) = 0 := by
  obtain ⟨a, rfl⟩ := hρ x
  rw [representedDescent_apply]
  exact hdiv a

theorem divergence_descent_exists (ρ : A →⋆ₐ[ℂ] B) (hρ : Function.Surjective ρ)
    (τ : B →ₗ[ℂ] ℂ) (hfaith : ∀ b, τ (star b * b) = 0 → b = 0)
    (D : A →ₗ[ℂ] A) (hmul : ∀ a b, D (a * b) = a * D b + D a * b)
    (hstar : ∀ a, D (star a) = star (D a)) (hdiv : ∀ a, τ (ρ (D a)) = 0) :
    ∃ E : B →ₗ[ℂ] B,
      (∀ a, E (ρ a) = ρ (D a)) ∧
      (∀ x y, E (x * y) = x * E y + E x * y) ∧
      (∀ x, E (star x) = star (E x)) ∧ (∀ x, τ (E x) = 0) := by
  let hk := divergence_kernel_invariant ρ τ hfaith D hmul hstar hdiv
  refine ⟨representedDescent ρ hρ D hk, ?_, ?_, ?_, ?_⟩
  · exact representedDescent_apply ρ hρ D hk
  · exact representedDescent_leibniz ρ hρ D hk hmul
  · exact representedDescent_star ρ hρ D hk hstar
  · exact representedDescent_divergence ρ hρ D hk τ hdiv

theorem representedDescent_unique (ρ : A →⋆ₐ[ℂ] B) (hρ : Function.Surjective ρ)
    (D : A →ₗ[ℂ] A) (hk : ∀ a, ρ a = 0 → ρ (D a) = 0)
    (E : B →ₗ[ℂ] B) (hE : ∀ a, E (ρ a) = ρ (D a)) :
    E = representedDescent ρ hρ D hk := by
  apply LinearMap.ext
  intro x
  obtain ⟨a, rfl⟩ := hρ x
  rw [hE, representedDescent_apply]

end CStarAbsorption
