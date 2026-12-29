import CStarAbsorption.ConcreteCyclicity

/-! # Identification of the source GNS bicommutant with the group von Neumann algebra -/
namespace CStarAbsorption
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000
open Complementation

theorem centralizer_normClosure {M : Type*} [Mul M] [TopologicalSpace M]
    [ContinuousMul M] [T2Space M] (S : Set M) :
    Set.centralizer (closure S) = Set.centralizer S := by
  apply Set.Subset.antisymm (Set.centralizer_subset subset_closure)
  intro x hx y hy
  exact closure_minimal (fun a ha => hx a ha)
    (isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)) hy

theorem starSubalgebra_subtype_range {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    (S : StarSubalgebra ℂ A) : S.subtype.range = S := by
  ext x
  exact ⟨fun ⟨a, ha⟩ => ha ▸ a.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩

theorem reducedGroup_bicommutant (G : Type) [Group G] :
    operatorBicommutant (reducedGroupAlgebra G) = groupVonNeumannAlgebra G := by
  apply SetLike.coe_injective
  rw [operatorBicommutant_coe, groupVonNeumannAlgebra_coe]
  change Set.centralizer (Set.centralizer (closure (groupStarAlgebra G : Set (GroupHilbert G →L[ℂ] GroupHilbert G)))) = _
  rw [centralizer_normClosure]

theorem reducedGroupRepresentation_bicommutant (G : Type) [Group G] :
    operatorBicommutant (reducedGroupAlgebra G).subtype.range = groupVonNeumannAlgebra G := by
  rw [starSubalgebra_subtype_range, reducedGroup_bicommutant]

noncomputable def groupVonNeumannToExtensionEquiv (G : Type) [Group G]
    (φ : reducedGroupAlgebra G ≃⋆ₐ[ℂ] extensionAlgebra G)
    (hφ : ∀ a, extensionState G (φ a) = canonicalTrace G a) :
    (groupVonNeumannAlgebra G).toStarSubalgebra ≃⋆ₐ[ℂ]
      (operatorBicommutant (extensionAlgebra G)).toStarSubalgebra := by
  rw [← reducedGroupRepresentation_bicommutant G,
    ← starSubalgebra_subtype_range (extensionAlgebra G)]
  exact concreteGNSBicommutantEquiv G φ hφ

theorem finiteRank_groupVonNeumann_extension_equiv (m : ℕ) :
    Nonempty
      ((groupVonNeumannAlgebra (FreeGroup (Fin (m + 2)))).toStarSubalgebra ≃⋆ₐ[ℂ]
        (operatorBicommutant (extensionAlgebra (FreeGroup (Fin (m + 2))))).toStarSubalgebra) :=
  let H := finiteRank_cstar_isomorphism_sequence m
  let Φ := Classical.choose H
  let HU := Classical.choose_spec H
  let h := Classical.choose_spec HU
  ⟨groupVonNeumannToExtensionEquiv (FreeGroup (Fin (m + 2))) (Φ 0) (h.1 0)⟩

end CStarAbsorption
