import CStarAbsorption.FreeCStarFactorExtension
import CStarAbsorption.CAAPConjugateImplementation

/-! Exact relative images and restoration of the implementation algebra after extension. -/
namespace CStarAbsorption
variable {A D C : Type*} [CStarAlgebra A] [CStarAlgebra D] [CStarAlgebra C]

theorem starSubalgebra_map_eq_of_eqOn (S : StarSubalgebra ℂ A)
    (f g : A →⋆ₐ[ℂ] C) (h : ∀ a ∈ S, f a = g a) : S.map f = S.map g :=
  SetLike.ext fun (c : C) => show c ∈ S.map f ↔ c ∈ S.map g from
    ⟨fun hc => match StarSubalgebra.mem_map.mp hc with
      | ⟨a, ha, he⟩ => StarSubalgebra.mem_map.mpr ⟨a, ha, (h a ha).symm.trans he⟩,
    fun hc => match StarSubalgebra.mem_map.mp hc with
      | ⟨a, ha, he⟩ => StarSubalgebra.mem_map.mpr ⟨a, ha, (h a ha).trans he⟩⟩

theorem coefficient_fixed_image (k : D →⋆ₐ[ℂ] C) (θ : A ≃⋆ₐ[ℂ] D)
    (m : A →⋆ₐ[ℂ] D) (Q : StarSubalgebra ℂ A) (hQ : ∀ a ∈ Q, θ a = m a) :
    (Q.map (θ : A →⋆ₐ[ℂ] D)).map k = (Q.map m).map k :=
  congrArg (fun S : StarSubalgebra ℂ D => S.map k)
    (starSubalgebra_map_eq_of_eqOn Q (θ : A →⋆ₐ[ℂ] D) m hQ)

theorem coefficient_implemented_image (k : D →⋆ₐ[ℂ] C) (θ : A ≃⋆ₐ[ℂ] D)
    (m : A →⋆ₐ[ℂ] D) (R : StarSubalgebra ℂ A) (T : unitary D)
    (hR : ∀ a ∈ R, θ a = (T : D) * m a * star (T : D)) :
    (R.map (θ : A →⋆ₐ[ℂ] D)).map k =
      unitaryConjugateAlgebra ⟨k T, Unitary.map_mem k T.property⟩ ((R.map m).map k) := by
  simp only [unitaryConjugateAlgebra, StarSubalgebra.map_map]
  apply starSubalgebra_map_eq_of_eqOn
  exact fun a ha => (congrArg k (hR a ha)).trans
    (by simp only [map_mul, map_star]; rfl)

/-- After extension, restore implementation on the original embedded algebra. -/
theorem factorExtension_caap_restore {B : Type*} [CStarAlgebra B]
    (i : A →⋆ₐ[ℂ] B) (k : D →⋆ₐ[ℂ] C) (θ : A ≃⋆ₐ[ℂ] D)
    (e : B ≃⋆ₐ[ℂ] C) (he : ∀ a, e (i a) = k (θ a))
    (τ : B → ℂ) (υ : C → ℂ) (ht : ∀ b, υ (e b) = τ b)
    (m : A →⋆ₐ[ℂ] D) (Q R : StarSubalgebra ℂ A) (T : unitary D)
    (hQ : ∀ a ∈ Q, θ a = m a)
    (hR : ∀ a ∈ R, θ a = (T : D) * m a * star (T : D))
    (h : RelativeNormCAAPWithImplementation τ i.range (Q.map i) (R.map i)) :
    RelativeNormCAAPWithImplementation υ k.range ((Q.map m).map k) ((R.map m).map k) :=
  (relativeNormCAAPWithImplementation_conjugate_iff υ k.range ((Q.map m).map k)
    ((R.map m).map k) ⟨k T, Unitary.map_mem k T.property⟩ ⟨T, rfl⟩).mpr
    (by simpa only [coefficient_fixed_image k θ m Q hQ,
      coefficient_implemented_image k θ m R T hR] using
      factorExtension_relativeNormCAAPWithImplementation i k θ e he τ υ ht Q R h)

end CStarAbsorption
