import CStarAbsorption.SpatialBicommutant
import CStarAbsorption.VacuumFaithfulness
import CStarAbsorption.FreeGroupRelativeClosures

/-! # Cyclicity of the concrete group and semicircular representations -/
namespace CStarAbsorption
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000
open Complementation

theorem reducedGroupRepresentation_cyclic (G : Type) [Group G] :
    DenseRange (cyclicEvaluation (reducedGroupAlgebra G).subtype.toAlgHom (groupDelta (1 : G))) := by
  change Dense (LinearMap.range (cyclicEvaluation
    (reducedGroupAlgebra G).subtype.toAlgHom (groupDelta (1 : G))) : Set (GroupHilbert G))
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  apply top_unique
  rw [← groupDelta_dense_span G]
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨g, rfl⟩
  refine ⟨regularElement g, ?_⟩
  change leftRegular g (groupDelta (1 : G)) = groupDelta g
  simpa only [mul_one] using leftRegular_delta g (1 : G)

theorem extensionRepresentation_cyclic (G : Type) [Group G] :
    DenseRange (cyclicEvaluation (extensionAlgebra G).subtype.toAlgHom (vacuum G)) := by
  apply (polynomialVacuumOrbit_dense G).mono
  rintro ξ ⟨x, hx, rfl⟩
  exact ⟨⟨x, (modelPolynomialAlgebra G).le_topologicalClosure hx⟩, rfl⟩

theorem concrete_isomorphism_vacuum_state (G : Type) [Group G]
    (φ : reducedGroupAlgebra G ≃⋆ₐ[ℂ] extensionAlgebra G)
    (hφ : ∀ a, extensionState G (φ a) = canonicalTrace G a) (a : reducedGroupAlgebra G) :
    inner ℂ (vacuum G) (((extensionAlgebra G).subtype (φ a)) (vacuum G)) =
      inner ℂ (groupDelta (1 : G)) (((reducedGroupAlgebra G).subtype a) (groupDelta (1 : G))) :=
  hφ a

noncomputable def concreteGNSBicommutantEquiv (G : Type) [Group G]
    (φ : reducedGroupAlgebra G ≃⋆ₐ[ℂ] extensionAlgebra G)
    (hφ : ∀ a, extensionState G (φ a) = canonicalTrace G a) :
    (operatorBicommutant (reducedGroupAlgebra G).subtype.range).toStarSubalgebra ≃⋆ₐ[ℂ]
      (operatorBicommutant (extensionAlgebra G).subtype.range).toStarSubalgebra :=
  cyclicComparison_bicommutantEquiv φ (reducedGroupAlgebra G).subtype (extensionAlgebra G).subtype
    (groupDelta (1 : G)) (vacuum G) (reducedGroupRepresentation_cyclic G)
    (extensionRepresentation_cyclic G) (concrete_isomorphism_vacuum_state G φ hφ)

theorem finiteRank_gns_bicommutant_equiv (m : ℕ) :
    Nonempty
      ((operatorBicommutant
        (reducedGroupAlgebra (FreeGroup (Fin (m + 2)))).subtype.range).toStarSubalgebra ≃⋆ₐ[ℂ]
      (operatorBicommutant
        (extensionAlgebra (FreeGroup (Fin (m + 2)))).subtype.range).toStarSubalgebra) :=
  let H := finiteRank_cstar_isomorphism_sequence m
  let Φ := Classical.choose H
  let HU := Classical.choose_spec H
  let h := Classical.choose_spec HU
  ⟨concreteGNSBicommutantEquiv (FreeGroup (Fin (m + 2))) (Φ 0) (h.1 0)⟩

end CStarAbsorption
