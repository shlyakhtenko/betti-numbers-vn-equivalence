import CStarAbsorption.CyclicGNSAutomorphism
import CStarAbsorption.SpatialFixedBicommutant

/-! Relative fixation and unitary implementation for general cyclic GNS extensions. -/
namespace CStarAbsorption
variable {A H : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H)
  (hcyc : DenseRange (cyclicEvaluation ρ.toAlgHom Ω))
  (α : A ≃⋆ₐ[ℂ] A)
  (hα : ∀ a, inner ℂ Ω (ρ (α a) Ω) = inner ℂ Ω (ρ a Ω))

theorem cyclicGNSAutomorphism_fixed (Q : Set A) (hfix : ∀ a ∈ Q, α a = a)
    (T : (operatorBicommutant ρ.range).toStarSubalgebra)
    (hT : T.val ∈ Set.centralizer (Set.centralizer (ρ '' Q))) :
    cyclicGNSAutomorphism ρ Ω hcyc α hα T = T :=
  Subtype.ext (spatial_fixed_bicommutant (cyclicAutomorphismUnitary ρ Ω hcyc α hα)
    (ρ '' Q) (fun _ ha => match ha with | ⟨b, hb, he⟩ => he ▸
      (cyclicAutomorphismUnitary_spatial ρ Ω hcyc α hα b).trans (congrArg ρ (hfix b hb)))
    T.val hT)

theorem cyclicGNSAutomorphism_inner (E : Set A) (u : unitary A)
    (hinner : ∀ a ∈ E, α a = u.val * a * star u.val)
    (T : (operatorBicommutant ρ.range).toStarSubalgebra)
    (hT : T.val ∈ Set.centralizer (Set.centralizer (ρ '' E))) :
    (cyclicGNSAutomorphism ρ Ω hcyc α hα T).val =
      ρ u.val * T.val * star (ρ u.val) :=
  spatial_inner_bicommutant (cyclicAutomorphismUnitary ρ Ω hcyc α hα)
    ⟨ρ u.val, Unitary.map_mem ρ u.property⟩ (ρ '' E)
    (fun a ha => match ha with | ⟨b, hb, he⟩ => he ▸
      ((cyclicAutomorphismUnitary_spatial ρ Ω hcyc α hα b).trans
        ((congrArg ρ (hinner b hb)).trans (by simp only [map_mul, map_star])))) T.val hT

theorem cyclicGNS_implementer_norm {B : Type*} [CStarAlgebra B]
    (σ : B →⋆ₐ[ℂ] (H →L[ℂ] H)) (u : unitary B) :
    ‖σ u.val - 1‖ ≤ ‖u.val - 1‖ := by
  simpa only [map_sub, map_one] using NonUnitalStarAlgHom.norm_apply_le σ (u.val - 1)

end CStarAbsorption
