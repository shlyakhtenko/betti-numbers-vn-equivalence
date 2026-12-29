import CStarAbsorption.InvariantSubspaceRepresentation

/-! Identify a von Neumann subalgebra after pulling it back into its ambient algebra. -/
namespace CStarAbsorption

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem vonNeumannSubalgebra_map_comap (M Q : VonNeumannAlgebra H)
    (hQ : Q.toStarSubalgebra ≤ M.toStarSubalgebra) :
    (Q.toStarSubalgebra.comap M.toStarSubalgebra.subtype).map
      M.toStarSubalgebra.subtype = Q.toStarSubalgebra := by
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha
  · intro hx
    exact ⟨⟨x, hQ hx⟩, hx, rfl⟩

theorem vonNeumannSubalgebra_comap_isClosed (M Q : VonNeumannAlgebra H) :
    IsClosed ((Q.toStarSubalgebra.comap M.toStarSubalgebra.subtype) :
      Set M.toStarSubalgebra) := by
  exact (vonNeumann_norm_isClosed Q).preimage continuous_subtype_val

theorem operatorBicommutant_vonNeumann (Q : VonNeumannAlgebra H) :
    operatorBicommutant Q.toStarSubalgebra = Q := by
  apply SetLike.coe_injective
  exact (operatorBicommutant_coe Q.toStarSubalgebra).trans Q.centralizer_centralizer

theorem vonNeumannSubalgebra_image_bicommutant (M Q : VonNeumannAlgebra H)
    (hQ : Q.toStarSubalgebra ≤ M.toStarSubalgebra) :
    operatorBicommutant ((Q.toStarSubalgebra.comap M.toStarSubalgebra.subtype).map
      M.toStarSubalgebra.subtype) = Q := by
  rw [vonNeumannSubalgebra_map_comap M Q hQ]
  exact operatorBicommutant_vonNeumann Q

end CStarAbsorption
