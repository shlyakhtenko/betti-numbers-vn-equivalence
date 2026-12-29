import CStarAbsorption.CyclicGNSInclusion

/-! Actual inclusions between generated von Neumann algebras. -/
namespace CStarAbsorption
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem generatedBicommutant_mono {S T : StarSubalgebra ℂ (H →L[ℂ] H)} (h : S ≤ T) :
    (operatorBicommutant S).toStarSubalgebra ≤ (operatorBicommutant T).toStarSubalgebra :=
  fun a ha =>
    show a ∈ (operatorBicommutant T : Set (H →L[ℂ] H)) from
      (operatorBicommutant_coe T).symm ▸
        (Set.centralizer_subset (Set.centralizer_subset h))
          ((operatorBicommutant_coe S) ▸
            (show a ∈ (operatorBicommutant S : Set (H →L[ℂ] H)) from ha))

theorem representedBicommutant_le_ambient {B : Type*} [CStarAlgebra B]
    (ρ : B →⋆ₐ[ℂ] (H →L[ℂ] H)) (A : StarSubalgebra ℂ B) :
    (operatorBicommutant (A.map ρ)).toStarSubalgebra ≤
      (operatorBicommutant ρ.range).toStarSubalgebra :=
  generatedBicommutant_mono (fun _ h => match h with | ⟨b, _, hb⟩ => ⟨b, hb⟩)

theorem representedBicommutant_mono {B : Type*} [CStarAlgebra B]
    (ρ : B →⋆ₐ[ℂ] (H →L[ℂ] H)) {A Q : StarSubalgebra ℂ B} (h : Q ≤ A) :
    (operatorBicommutant (Q.map ρ)).toStarSubalgebra ≤
      (operatorBicommutant (A.map ρ)).toStarSubalgebra :=
  generatedBicommutant_mono (fun _ hx => match hx with | ⟨b, hb, he⟩ => ⟨b, h hb, he⟩)

end CStarAbsorption
