import CStarAbsorption.ConcreteGNSRelative
import CStarAbsorption.CanonicalGNSConvergence
import CStarAbsorption.SpatialWeakContinuity

/-! Explicit spatial GNS equivalences on the named von Neumann algebras. -/
namespace CStarAbsorption
open Complementation Filter
open scoped Topology
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

theorem concreteGNSUnitary_image_algebra (G : Type) [Group G]
    (φ : reducedGroupAlgebra G ≃⋆ₐ[ℂ] extensionAlgebra G)
    (hφ : ∀ a, extensionState G (φ a) = canonicalTrace G a) :
    (concreteGNSUnitary G φ hφ).conjStarAlgEquiv ''
      (reducedGroupAlgebra G : Set (GroupHilbert G →L[ℂ] GroupHilbert G)) =
      (extensionAlgebra G : Set (ListHilbert G →L[ℂ] ListHilbert G)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨a, ha, rfl⟩
    rw [concreteGNSUnitary_spatial G φ hφ (⟨a, ha⟩ : reducedGroupAlgebra G)]
    exact (φ ⟨a, ha⟩).property
  · intro b hb
    refine ⟨(φ.symm ⟨b, hb⟩).val, (φ.symm ⟨b, hb⟩).property, ?_⟩
    rw [concreteGNSUnitary_spatial]
    exact congrArg Subtype.val (φ.apply_symm_apply ⟨b, hb⟩)

theorem concreteGNSUnitary_image_bicommutant (G : Type) [Group G]
    (φ : reducedGroupAlgebra G ≃⋆ₐ[ℂ] extensionAlgebra G)
    (hφ : ∀ a, extensionState G (φ a) = canonicalTrace G a) :
    (concreteGNSUnitary G φ hφ).conjStarAlgEquiv ''
      (groupVonNeumannAlgebra G : Set (GroupHilbert G →L[ℂ] GroupHilbert G)) =
      (operatorBicommutant (extensionAlgebra G) : Set (ListHilbert G →L[ℂ] ListHilbert G)) := by
  simpa only [reducedGroup_bicommutant] using
    spatial_image_bicommutant (concreteGNSUnitary G φ hφ)
      (reducedGroupAlgebra G) (extensionAlgebra G) (concreteGNSUnitary_image_algebra G φ hφ)

noncomputable def concreteGroupGNSEquiv (G : Type) [Group G]
    (φ : reducedGroupAlgebra G ≃⋆ₐ[ℂ] extensionAlgebra G)
    (hφ : ∀ a, extensionState G (φ a) = canonicalTrace G a) :
    (groupVonNeumannAlgebra G).toStarSubalgebra ≃⋆ₐ[ℂ]
      (operatorBicommutant (extensionAlgebra G)).toStarSubalgebra :=
  operatorSubalgebraEquivOfImage (concreteGNSUnitary G φ hφ).conjStarAlgEquiv
    (groupVonNeumannAlgebra G).toStarSubalgebra
    (operatorBicommutant (extensionAlgebra G)).toStarSubalgebra
    (concreteGNSUnitary_image_bicommutant G φ hφ)

theorem concreteGroupGNSEquiv_apply (G : Type) [Group G]
    (φ : reducedGroupAlgebra G ≃⋆ₐ[ℂ] extensionAlgebra G)
    (hφ : ∀ a, extensionState G (φ a) = canonicalTrace G a)
    (T : (groupVonNeumannAlgebra G).toStarSubalgebra) :
    (concreteGroupGNSEquiv G φ hφ T).val =
      (concreteGNSUnitary G φ hφ).conjStarAlgEquiv T.val := rfl

theorem concreteGroupGNSEquiv_vacuum_state (G : Type) [Group G]
    (φ : reducedGroupAlgebra G ≃⋆ₐ[ℂ] extensionAlgebra G)
    (hφ : ∀ a, extensionState G (φ a) = canonicalTrace G a)
    (T : (groupVonNeumannAlgebra G).toStarSubalgebra) :
    inner ℂ (vacuum G) ((concreteGroupGNSEquiv G φ hφ T).val (vacuum G)) =
      inner ℂ (groupDelta (1 : G)) (T.val (groupDelta (1 : G))) := by
  rw [concreteGroupGNSEquiv_apply, concreteGNS_spatial_vacuum,
    ← concreteGNSUnitary_vacuum G φ hφ, (concreteGNSUnitary G φ hφ).inner_map_map]

theorem concreteGroupGNSEquiv_reduced (G : Type) [Group G]
    (φ : reducedGroupAlgebra G ≃⋆ₐ[ℂ] extensionAlgebra G)
    (hφ : ∀ a, extensionState G (φ a) = canonicalTrace G a) (a : reducedGroupAlgebra G) :
    (concreteGroupGNSEquiv G φ hφ
      ⟨a.val, reducedGroupAlgebra_le_vonNeumann G a.property⟩).val = (φ a).val := by
  rw [concreteGroupGNSEquiv_apply]
  exact concreteGNSUnitary_spatial G φ hφ a

theorem concreteGroupGNSEquiv_vacuum_norm_tendsto (G : Type) [Group G] {I : Type*}
    (l : Filter I) (φ : I → reducedGroupAlgebra G ≃⋆ₐ[ℂ] extensionAlgebra G)
    (hφ : ∀ n a, extensionState G (φ n a) = canonicalTrace G a)
    (hconv : ∀ a, Tendsto (fun n => φ n a) l (𝓝 (reducedInclusion G a)))
    (T : (groupVonNeumannAlgebra G).toStarSubalgebra) :
    Tendsto (fun n => ‖((concreteGroupGNSEquiv G (φ n) (hφ n) T).val -
      (groupVonNeumannInclusion G T).val) (vacuum G)‖) l (𝓝 0) := by
  simpa only [concreteGroupGNSEquiv_apply] using
    concreteGNS_canonical_vacuum_norm_tendsto G l φ hφ hconv T

theorem freeGroup_GNSEquiv_fixed {ι : Type} (i : ι)
    (φ : reducedGroupAlgebra (FreeGroup ι) ≃⋆ₐ[ℂ] extensionAlgebra (FreeGroup ι))
    (hφ : ∀ a, extensionState (FreeGroup ι) (φ a) = canonicalTrace (FreeGroup ι) a)
    (hfix : ∀ a, reducedInclusion (FreeGroup ι) a ∈ freeGroupFixedCStar i →
      φ a = reducedInclusion (FreeGroup ι) a)
    (T : (groupVonNeumannAlgebra (FreeGroup ι)).toStarSubalgebra)
    (hT : T.val ∈ Set.centralizer (Set.centralizer
      (Set.range (fun k : {k : ι // k ≠ i} => leftRegularOperator (FreeGroup.of k.val))))) :
    concreteGroupGNSEquiv (FreeGroup ι) φ hφ T = groupVonNeumannInclusion (FreeGroup ι) T := by
  apply Subtype.ext
  rw [concreteGroupGNSEquiv_apply, groupVonNeumannInclusion_apply]
  exact freeGroup_GNS_fixed_bicommutant i φ hφ hfix T.val hT

theorem freeGroup_GNSEquiv_inner {ι : Type} (i : ι)
    (φ : reducedGroupAlgebra (FreeGroup ι) ≃⋆ₐ[ℂ] extensionAlgebra (FreeGroup ι))
    (hφ : ∀ a, extensionState (FreeGroup ι) (φ a) = canonicalTrace (FreeGroup ι) a)
    (U : extensionAlgebra (FreeGroup ι)) (hU : star U * U = 1 ∧ U * star U = 1)
    (hinner : ∀ a, reducedInclusion (FreeGroup ι) a ∈ freeGroupCyclicCStar i →
      φ a = U * reducedInclusion (FreeGroup ι) a * star U)
    (T : (groupVonNeumannAlgebra (FreeGroup ι)).toStarSubalgebra)
    (hT : T.val ∈ Set.centralizer (Set.centralizer
      ({leftRegularOperator (FreeGroup.of i)} : Set _))) :
    (concreteGroupGNSEquiv (FreeGroup ι) φ hφ T).val =
      U.val * (groupVonNeumannInclusion (FreeGroup ι) T).val * star U.val := by
  rw [concreteGroupGNSEquiv_apply, groupVonNeumannInclusion_apply]
  exact freeGroup_GNS_inner_bicommutant i φ hφ U hU hinner T.val hT

theorem concreteGroupGNSEquiv_wot_tendsto (G : Type) [Group G]
    (φ : reducedGroupAlgebra G ≃⋆ₐ[ℂ] extensionAlgebra G)
    (hφ : ∀ a, extensionState G (φ a) = canonicalTrace G a)
    {I : Type*} {l : Filter I}
    {f : I → (groupVonNeumannAlgebra G).toStarSubalgebra}
    {T : (groupVonNeumannAlgebra G).toStarSubalgebra}
    (h : Tendsto (fun n => ContinuousLinearMapWOT.ofCLM (f n).val) l
      (𝓝 (ContinuousLinearMapWOT.ofCLM T.val))) :
    Tendsto (fun n => ContinuousLinearMapWOT.ofCLM
      (concreteGroupGNSEquiv G φ hφ (f n)).val) l
      (𝓝 (ContinuousLinearMapWOT.ofCLM (concreteGroupGNSEquiv G φ hφ T).val)) := by
  simpa only [concreteGroupGNSEquiv_apply, spatialWOT] using
    spatialWOT_tendsto (concreteGNSUnitary G φ hφ) h

theorem concreteGroupGNSEquiv_symm_apply (G : Type) [Group G]
    (φ : reducedGroupAlgebra G ≃⋆ₐ[ℂ] extensionAlgebra G)
    (hφ : ∀ a, extensionState G (φ a) = canonicalTrace G a)
    (T : (operatorBicommutant (extensionAlgebra G)).toStarSubalgebra) :
    ((concreteGroupGNSEquiv G φ hφ).symm T).val =
      (concreteGNSUnitary G φ hφ).conjStarAlgEquiv.symm T.val := by
  have h := congrArg Subtype.val ((concreteGroupGNSEquiv G φ hφ).apply_symm_apply T)
  rw [concreteGroupGNSEquiv_apply] at h
  simpa only [(concreteGNSUnitary G φ hφ).conjStarAlgEquiv.symm_apply_apply] using
    congrArg (concreteGNSUnitary G φ hφ).conjStarAlgEquiv.symm h

theorem concreteGroupGNSEquiv_symm_wot_tendsto (G : Type) [Group G]
    (φ : reducedGroupAlgebra G ≃⋆ₐ[ℂ] extensionAlgebra G)
    (hφ : ∀ a, extensionState G (φ a) = canonicalTrace G a)
    {I : Type*} {l : Filter I}
    {f : I → (operatorBicommutant (extensionAlgebra G)).toStarSubalgebra}
    {T : (operatorBicommutant (extensionAlgebra G)).toStarSubalgebra}
    (h : Tendsto (fun n => ContinuousLinearMapWOT.ofCLM (f n).val) l
      (𝓝 (ContinuousLinearMapWOT.ofCLM T.val))) :
    Tendsto (fun n => ContinuousLinearMapWOT.ofCLM
      ((concreteGroupGNSEquiv G φ hφ).symm (f n)).val) l
      (𝓝 (ContinuousLinearMapWOT.ofCLM ((concreteGroupGNSEquiv G φ hφ).symm T).val)) := by
  simpa only [concreteGroupGNSEquiv_symm_apply,
    LinearIsometryEquiv.symm_conjStarAlgEquiv, spatialWOT] using
    spatialWOT_tendsto (concreteGNSUnitary G φ hφ).symm h

end CStarAbsorption
