import CStarAbsorption.TailCompression
import CStarAbsorption.HeadAmplificationInclusion
import CStarAbsorption.SpatialBicommutant

/-! Head amplification carries the group bicommutant into the extension bicommutant. -/
namespace CStarAbsorption
open Complementation

theorem headAmplification_mem_bicommutant {G : Type*} [Group G]
    (T : GroupHilbert G →L[ℂ] GroupHilbert G) (hT : T ∈ groupVonNeumannAlgebra G) :
    headAmplification T ∈ operatorBicommutant (extensionAlgebra G) := by
  change headAmplification T ∈
    (operatorBicommutant (extensionAlgebra G) : Set (ListHilbert G →L[ℂ] ListHilbert G))
  rw [operatorBicommutant_coe]
  change T ∈ (groupVonNeumannAlgebra G : Set (GroupHilbert G →L[ℂ] GroupHilbert G)) at hT
  rw [groupVonNeumannAlgebra_coe] at hT
  intro R hR
  apply headAmplification_commutes_of_tailCompression
  intro s t
  apply hT
  intro a ha
  have ha' : a ∈ reducedGroupAlgebra G := (groupStarAlgebra G).le_topologicalClosure ha
  have hRa : R * headAmplification a = headAmplification a * R := by
    rw [headAmplification_reduced_inclusion (⟨a, ha'⟩ : reducedGroupAlgebra G)]
    exact (hR _ (reducedInclusion G ⟨a, ha'⟩).property).symm
  exact (tailCompression_commutes R a hRa s t).symm

noncomputable def groupVonNeumannInclusion (G : Type*) [Group G] :
    (groupVonNeumannAlgebra G).toStarSubalgebra →⋆ₐ[ℂ]
      (operatorBicommutant (extensionAlgebra G)).toStarSubalgebra :=
  ((headAmplificationHom G).comp (groupVonNeumannAlgebra G).toStarSubalgebra.subtype).codRestrict
    (operatorBicommutant (extensionAlgebra G)).toStarSubalgebra
    (fun T => headAmplification_mem_bicommutant T.val T.property)

theorem groupVonNeumannInclusion_apply {G : Type*} [Group G]
    (T : (groupVonNeumannAlgebra G).toStarSubalgebra) :
    (groupVonNeumannInclusion G T).val = headAmplification T.val := rfl

theorem groupVonNeumannInclusion_isometry (G : Type*) [Group G] :
    Isometry (groupVonNeumannInclusion G) := by
  apply AddMonoidHomClass.isometry_of_norm
  intro T
  exact headAmplification_norm T.val

theorem groupVonNeumannInclusion_injective (G : Type*) [Group G] :
    Function.Injective (groupVonNeumannInclusion G) :=
  (groupVonNeumannInclusion_isometry G).injective

theorem groupVonNeumannInclusion_vacuum {G : Type*} [Group G]
    (T : (groupVonNeumannAlgebra G).toStarSubalgebra) :
    (groupVonNeumannInclusion G T).val (vacuum G) =
      tailEmbedding G [] (T.val (groupDelta (1 : G))) :=
  headAmplification_vacuum T.val

end CStarAbsorption
