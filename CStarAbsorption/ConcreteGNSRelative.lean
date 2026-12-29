import CStarAbsorption.ConcreteGNSConvergence
import CStarAbsorption.RelativeBicommutantTransport
import CStarAbsorption.HeadAmplificationInclusion

/-! Relative bicommutant restrictions for the concrete GNS maps. -/
namespace CStarAbsorption
open Complementation
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

theorem concreteGNSUnitary_spatial (G : Type) [Group G]
    (φ : reducedGroupAlgebra G ≃⋆ₐ[ℂ] extensionAlgebra G)
    (hφ : ∀ a, extensionState G (φ a) = canonicalTrace G a) (a : reducedGroupAlgebra G) :
    (concreteGNSUnitary G φ hφ).conjStarAlgEquiv a.val = (φ a).val :=
  (cyclicComparison_spatial φ (reducedGroupAlgebra G).subtype.toAlgHom
    (extensionAlgebra G).subtype.toAlgHom (groupDelta (1 : G)) (vacuum G)
    (reducedGroupRepresentation_cyclic G) (extensionRepresentation_cyclic G)
    (cyclicComparison_inner_of_state φ (groupDelta (1 : G)) (vacuum G)
      (reducedGroupAlgebra G).subtype (extensionAlgebra G).subtype
      (concrete_isomorphism_vacuum_state G φ hφ)) a).symm

theorem concreteGNS_fixed_bicommutant (G : Type) [Group G]
    (φ : reducedGroupAlgebra G ≃⋆ₐ[ℂ] extensionAlgebra G)
    (hφ : ∀ a, extensionState G (φ a) = canonicalTrace G a)
    (B : Set (reducedGroupAlgebra G))
    (hfix : ∀ a ∈ B, φ a = reducedInclusion G a)
    (T : GroupHilbert G →L[ℂ] GroupHilbert G)
    (hT : T ∈ Set.centralizer (Set.centralizer (Subtype.val '' B))) :
    (concreteGNSUnitary G φ hφ).conjStarAlgEquiv T = headAmplification T := by
  apply spatial_eq_headAmplification_on_bicommutant _ _ _ T hT
  rintro _ ⟨a, ha, rfl⟩
  rw [concreteGNSUnitary_spatial, hfix a ha]
  exact (headAmplification_reduced_inclusion a).symm

theorem freeGroup_fixed_generator_mem {ι : Type} (i : ι) (k : {k : ι // k ≠ i}) :
    reducedInclusion (FreeGroup ι) (regularElement (FreeGroup.of k.val)) ∈
      freeGroupFixedCStar i := by
  apply (StarAlgebra.adjoin ℂ _).le_topologicalClosure
  exact StarAlgebra.subset_adjoin ℂ _ ⟨k, rfl⟩

theorem freeGroup_GNS_fixed_bicommutant {ι : Type} (i : ι)
    (φ : reducedGroupAlgebra (FreeGroup ι) ≃⋆ₐ[ℂ] extensionAlgebra (FreeGroup ι))
    (hφ : ∀ a, extensionState (FreeGroup ι) (φ a) = canonicalTrace (FreeGroup ι) a)
    (hfix : ∀ a, reducedInclusion (FreeGroup ι) a ∈ freeGroupFixedCStar i →
      φ a = reducedInclusion (FreeGroup ι) a)
    (T : GroupHilbert (FreeGroup ι) →L[ℂ] GroupHilbert (FreeGroup ι))
    (hT : T ∈ Set.centralizer (Set.centralizer
      (Set.range (fun k : {k : ι // k ≠ i} => leftRegularOperator (FreeGroup.of k.val))))) :
    (concreteGNSUnitary (FreeGroup ι) φ hφ).conjStarAlgEquiv T = headAmplification T := by
  apply spatial_eq_headAmplification_on_bicommutant _ _ _ T hT
  rintro _ ⟨k, rfl⟩
  change (concreteGNSUnitary (FreeGroup ι) φ hφ).conjStarAlgEquiv
    (regularElement (FreeGroup.of k.val)).val = _
  rw [concreteGNSUnitary_spatial, hfix _ (freeGroup_fixed_generator_mem i k)]
  exact (headAmplification_reduced_inclusion (regularElement (FreeGroup.of k.val))).symm

theorem spatial_eq_conjugated_amplification_on_bicommutant {G : Type*}
    (W : GroupHilbert G ≃ₗᵢ[ℂ] ListHilbert G)
    (V : ListHilbert G ≃ₗᵢ[ℂ] ListHilbert G)
    (S : Set (GroupHilbert G →L[ℂ] GroupHilbert G))
    (hS : ∀ a ∈ S, W.conjStarAlgEquiv a = V.conjStarAlgEquiv (headAmplification a))
    (T : GroupHilbert G →L[ℂ] GroupHilbert G)
    (hT : T ∈ Set.centralizer (Set.centralizer S)) :
    W.conjStarAlgEquiv T = V.conjStarAlgEquiv (headAmplification T) := by
  apply V.conjStarAlgEquiv.symm.injective
  change V.conjStarAlgEquiv.symm (W.conjStarAlgEquiv T) =
    V.conjStarAlgEquiv.symm (V.conjStarAlgEquiv (headAmplification T))
  rw [V.conjStarAlgEquiv.symm_apply_apply]
  change (W.trans V.symm).conjStarAlgEquiv T = headAmplification T
  apply spatial_eq_headAmplification_on_bicommutant _ S _ T hT
  intro a ha
  change V.conjStarAlgEquiv.symm (W.conjStarAlgEquiv a) = headAmplification a
  rw [hS a ha, V.conjStarAlgEquiv.symm_apply_apply]

theorem spatial_eq_unitary_amplification_on_bicommutant {G : Type*}
    (W : GroupHilbert G ≃ₗᵢ[ℂ] ListHilbert G)
    (u : unitary (ListHilbert G →L[ℂ] ListHilbert G))
    (S : Set (GroupHilbert G →L[ℂ] GroupHilbert G))
    (hS : ∀ a ∈ S, W.conjStarAlgEquiv a = u.val * headAmplification a * star u.val)
    (T : GroupHilbert G →L[ℂ] GroupHilbert G)
    (hT : T ∈ Set.centralizer (Set.centralizer S)) :
    W.conjStarAlgEquiv T = u.val * headAmplification T * star u.val :=
  spatial_eq_conjugated_amplification_on_bicommutant W
    (Unitary.linearIsometryEquiv u) S hS T hT

theorem concreteGNS_inner_bicommutant (G : Type) [Group G]
    (φ : reducedGroupAlgebra G ≃⋆ₐ[ℂ] extensionAlgebra G)
    (hφ : ∀ a, extensionState G (φ a) = canonicalTrace G a)
    (U : extensionAlgebra G) (hU : star U * U = 1 ∧ U * star U = 1)
    (B : Set (reducedGroupAlgebra G))
    (hinner : ∀ a ∈ B, φ a = U * reducedInclusion G a * star U)
    (T : GroupHilbert G →L[ℂ] GroupHilbert G)
    (hT : T ∈ Set.centralizer (Set.centralizer (Subtype.val '' B))) :
    (concreteGNSUnitary G φ hφ).conjStarAlgEquiv T =
      U.val * headAmplification T * star U.val := by
  let u : unitary (ListHilbert G →L[ℂ] ListHilbert G) :=
    ⟨U.val, ⟨congrArg Subtype.val hU.1, congrArg Subtype.val hU.2⟩⟩
  apply spatial_eq_unitary_amplification_on_bicommutant _ u _ _ T hT
  rintro _ ⟨a, ha, rfl⟩
  rw [concreteGNSUnitary_spatial, hinner a ha]
  change U.val * (reducedInclusion G a).val * star U.val =
    U.val * headAmplification a.val * star U.val
  rw [headAmplification_reduced_inclusion]

theorem freeGroup_cyclic_generator_mem {ι : Type} (i : ι) :
    reducedInclusion (FreeGroup ι) (regularElement (FreeGroup.of i)) ∈
      freeGroupCyclicCStar i := by
  apply (StarAlgebra.adjoin ℂ _).le_topologicalClosure
  exact StarAlgebra.subset_adjoin ℂ _ (Set.mem_singleton _)

theorem freeGroup_GNS_inner_bicommutant {ι : Type} (i : ι)
    (φ : reducedGroupAlgebra (FreeGroup ι) ≃⋆ₐ[ℂ] extensionAlgebra (FreeGroup ι))
    (hφ : ∀ a, extensionState (FreeGroup ι) (φ a) = canonicalTrace (FreeGroup ι) a)
    (U : extensionAlgebra (FreeGroup ι)) (hU : star U * U = 1 ∧ U * star U = 1)
    (hinner : ∀ a, reducedInclusion (FreeGroup ι) a ∈ freeGroupCyclicCStar i →
      φ a = U * reducedInclusion (FreeGroup ι) a * star U)
    (T : GroupHilbert (FreeGroup ι) →L[ℂ] GroupHilbert (FreeGroup ι))
    (hT : T ∈ Set.centralizer (Set.centralizer
      ({leftRegularOperator (FreeGroup.of i)} : Set _))) :
    (concreteGNSUnitary (FreeGroup ι) φ hφ).conjStarAlgEquiv T =
      U.val * headAmplification T * star U.val := by
  refine concreteGNS_inner_bicommutant (FreeGroup ι) φ hφ U hU
    {regularElement (FreeGroup.of i)} ?_ T ?_
  · intro a ha
    obtain rfl := Set.mem_singleton_iff.mp ha
    exact hinner _ (freeGroup_cyclic_generator_mem i)
  · simpa only [Set.image_singleton] using hT

end CStarAbsorption
