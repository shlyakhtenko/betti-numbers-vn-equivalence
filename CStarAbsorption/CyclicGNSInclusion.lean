import CStarAbsorption.CyclicGNSRelative
import CStarAbsorption.RelativeVectorAAP

/-! Canonical inclusions and continuity of the general GNS extension. -/
namespace CStarAbsorption
variable {B H : Type*} [CStarAlgebra B]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

noncomputable def gnsRepresentationIntoBicommutant (ρ : B →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    B →⋆ₐ[ℂ] (operatorBicommutant ρ.range).toStarSubalgebra :=
  ρ.codRestrict _ (fun b =>
    show ρ b ∈ (operatorBicommutant ρ.range : Set (H →L[ℂ] H)) from
      (operatorBicommutant_coe ρ.range).symm ▸
        Set.subset_centralizer_centralizer (show ρ b ∈ ρ.range from ⟨b, rfl⟩))

theorem represented_mem_subalgebra_bicommutant (ρ : B →⋆ₐ[ℂ] (H →L[ℂ] H))
    (A : StarSubalgebra ℂ B) {b : B} (hb : b ∈ A) :
    ρ b ∈ (operatorBicommutant (A.map ρ)).toStarSubalgebra :=
  show ρ b ∈ (operatorBicommutant (A.map ρ) : Set (H →L[ℂ] H)) from
    (operatorBicommutant_coe (A.map ρ)).symm ▸
      Set.subset_centralizer_centralizer (show ρ b ∈ A.map ρ from ⟨b, hb, rfl⟩)

theorem cyclicGNSAutomorphism_wot_continuous
    (ρ : B →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H)
    (hcyc : DenseRange (cyclicEvaluation ρ.toAlgHom Ω)) (α : B ≃⋆ₐ[ℂ] B)
    (hα : ∀ a, inner ℂ Ω (ρ (α a) Ω) = inner ℂ Ω (ρ a Ω)) :
    OperatorWOTContinuous (operatorBicommutant ρ.range).toStarSubalgebra
      (cyclicGNSAutomorphism ρ Ω hcyc α hα) :=
  (spatialWOT_continuous (cyclicAutomorphismUnitary ρ Ω hcyc α hα)).comp
    continuous_subtype_val

theorem cyclicGNSAutomorphism_on_represented
    (ρ : B →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H)
    (hcyc : DenseRange (cyclicEvaluation ρ.toAlgHom Ω)) (α : B ≃⋆ₐ[ℂ] B)
    (hα : ∀ a, inner ℂ Ω (ρ (α a) Ω) = inner ℂ Ω (ρ a Ω)) (b : B) :
    cyclicGNSAutomorphism ρ Ω hcyc α hα (gnsRepresentationIntoBicommutant ρ b) =
      gnsRepresentationIntoBicommutant ρ (α b) :=
  Subtype.ext (cyclicAutomorphismUnitary_spatial ρ Ω hcyc α hα b)

end CStarAbsorption
