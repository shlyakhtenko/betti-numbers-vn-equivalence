import CStarAbsorption.GroupBicommutantIdentification
import CStarAbsorption.SingletonSector
import CStarAbsorption.IsometryDenseConvergence

/-! # Convergence of the concrete GNS implementing unitaries -/
namespace CStarAbsorption
open Complementation Filter
open scoped Topology
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

noncomputable def concreteGNSUnitary (G : Type) [Group G]
    (φ : reducedGroupAlgebra G ≃⋆ₐ[ℂ] extensionAlgebra G)
    (hφ : ∀ a, extensionState G (φ a) = canonicalTrace G a) :
    GroupHilbert G ≃ₗᵢ[ℂ] ListHilbert G :=
  cyclicComparison φ (reducedGroupAlgebra G).subtype.toAlgHom
    (extensionAlgebra G).subtype.toAlgHom (groupDelta (1 : G)) (vacuum G)
    (reducedGroupRepresentation_cyclic G) (extensionRepresentation_cyclic G)
    (cyclicComparison_inner_of_state φ (groupDelta (1 : G)) (vacuum G)
      (reducedGroupAlgebra G).subtype (extensionAlgebra G).subtype
      (concrete_isomorphism_vacuum_state G φ hφ))

theorem concreteGNSUnitary_evaluation (G : Type) [Group G]
    (φ : reducedGroupAlgebra G ≃⋆ₐ[ℂ] extensionAlgebra G)
    (hφ : ∀ a, extensionState G (φ a) = canonicalTrace G a) (a : reducedGroupAlgebra G) :
    concreteGNSUnitary G φ hφ (a.val (groupDelta (1 : G))) = (φ a).val (vacuum G) :=
  cyclicComparison_evaluation φ (reducedGroupAlgebra G).subtype.toAlgHom
    (extensionAlgebra G).subtype.toAlgHom (groupDelta (1 : G)) (vacuum G)
    (reducedGroupRepresentation_cyclic G) (extensionRepresentation_cyclic G)
    (cyclicComparison_inner_of_state φ (groupDelta (1 : G)) (vacuum G)
      (reducedGroupAlgebra G).subtype (extensionAlgebra G).subtype
      (concrete_isomorphism_vacuum_state G φ hφ)) a

theorem reducedInclusion_vacuum_tail (G : Type) [Group G] (a : reducedGroupAlgebra G) :
    (reducedInclusion G a).val (vacuum G) =
      tailEmbedding G [] (a.val (groupDelta (1 : G))) := by
  have h := tailEmbedding_reduced_apply [] a (groupDelta (1 : G))
  simpa only [tailEmbedding_delta] using h

theorem concreteGNSUnitary_tendsto (G : Type) [Group G] {I : Type*} (l : Filter I)
    (φ : I → reducedGroupAlgebra G ≃⋆ₐ[ℂ] extensionAlgebra G)
    (hφ : ∀ n a, extensionState G (φ n a) = canonicalTrace G a)
    (hconv : ∀ a, Tendsto (fun n => φ n a) l (𝓝 (reducedInclusion G a)))
    (x : GroupHilbert G) :
    Tendsto (fun n => concreteGNSUnitary G (φ n) (hφ n) x) l
      (𝓝 (tailEmbedding G [] x)) := by
  apply isometry_tendsto_of_denseRange
    (cyclicEvaluation (reducedGroupAlgebra G).subtype.toAlgHom (groupDelta (1 : G)))
    (reducedGroupRepresentation_cyclic G)
    (fun n => concreteGNSUnitary G (φ n) (hφ n)) (tailEmbedding G [])
    (fun n => (concreteGNSUnitary G (φ n) (hφ n)).isometry)
    (tailEmbedding G []).isometry l ?_ x
  intro a
  change Tendsto (fun n => concreteGNSUnitary G (φ n) (hφ n)
    (a.val (groupDelta (1 : G)))) l
    (𝓝 (tailEmbedding G [] (a.val (groupDelta (1 : G)))))
  simp_rw [concreteGNSUnitary_evaluation]
  rw [← reducedInclusion_vacuum_tail]
  exact ((ContinuousLinearMap.apply ℂ (ListHilbert G) (vacuum G)).continuous.comp
    continuous_subtype_val).continuousAt.tendsto.comp (hconv a)

theorem concreteGNSUnitary_vacuum (G : Type) [Group G]
    (φ : reducedGroupAlgebra G ≃⋆ₐ[ℂ] extensionAlgebra G)
    (hφ : ∀ a, extensionState G (φ a) = canonicalTrace G a) :
    concreteGNSUnitary G φ hφ (groupDelta (1 : G)) = vacuum G := by
  simpa using concreteGNSUnitary_evaluation G φ hφ (1 : reducedGroupAlgebra G)

theorem concreteGNS_spatial_vacuum (G : Type) [Group G]
    (φ : reducedGroupAlgebra G ≃⋆ₐ[ℂ] extensionAlgebra G)
    (hφ : ∀ a, extensionState G (φ a) = canonicalTrace G a)
    (T : GroupHilbert G →L[ℂ] GroupHilbert G) :
    (concreteGNSUnitary G φ hφ).conjStarAlgEquiv T (vacuum G) =
      concreteGNSUnitary G φ hφ (T (groupDelta (1 : G))) := by
  have hs : (concreteGNSUnitary G φ hφ).symm (vacuum G) = groupDelta (1 : G) :=
    (congrArg (concreteGNSUnitary G φ hφ).symm
      (concreteGNSUnitary_vacuum G φ hφ)).symm.trans
      ((concreteGNSUnitary G φ hφ).symm_apply_apply (groupDelta (1 : G)))
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, hs]

theorem concreteGNS_spatial_vacuum_tendsto (G : Type) [Group G] {I : Type*} (l : Filter I)
    (φ : I → reducedGroupAlgebra G ≃⋆ₐ[ℂ] extensionAlgebra G)
    (hφ : ∀ n a, extensionState G (φ n a) = canonicalTrace G a)
    (hconv : ∀ a, Tendsto (fun n => φ n a) l (𝓝 (reducedInclusion G a)))
    (T : GroupHilbert G →L[ℂ] GroupHilbert G) :
    Tendsto (fun n => (concreteGNSUnitary G (φ n) (hφ n)).conjStarAlgEquiv T (vacuum G)) l
      (𝓝 (tailEmbedding G [] (T (groupDelta (1 : G))))) := by
  simpa only [concreteGNS_spatial_vacuum] using
    concreteGNSUnitary_tendsto G l φ hφ hconv (T (groupDelta (1 : G)))

end CStarAbsorption
