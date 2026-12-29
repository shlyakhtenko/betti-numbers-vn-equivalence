import CStarAbsorption.FreeRealizationCStarSequence

/-! Explicit images of the norm-closed relative generator algebras. -/
namespace CStarAbsorption
open Complementation
open scoped CStarAlgebra
set_option maxHeartbeats 800000

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

theorem starAlgEquiv_map_closed_adjoin (e : A ≃⋆ₐ[ℂ] B) (s : Set A) :
    ((StarAlgebra.adjoin ℂ s).topologicalClosure).map (e : A →⋆ₐ[ℂ] B) =
      (StarAlgebra.adjoin ℂ (e '' s)).topologicalClosure := by
  let eh : A ≃ₜ B := { e.toAlgEquiv.toEquiv with
    continuous_toFun := (StarAlgEquiv.isometry e).continuous
    continuous_invFun := (StarAlgEquiv.isometry e.symm).continuous }
  rw [← StarSubalgebra.topologicalClosure_map _ (e : A →⋆ₐ[ℂ] B)
    eh.isClosedMap (StarAlgEquiv.isometry e).continuous, StarAlgHom.map_adjoin]
  rfl

variable {ι : Type} (i : ι) {C : Type*} [CStarAlgebra C]
    (e : extensionAlgebra (FreeGroup ι) ≃⋆ₐ[ℂ] C)

theorem freeGroupFixedCStar_map :
    (freeGroupFixedCStar i).map (e : _ →⋆ₐ[ℂ] C) =
      (StarAlgebra.adjoin ℂ (Set.range (fun k : {k : ι // k ≠ i} =>
        e (reducedInclusion (FreeGroup ι) (regularElement (FreeGroup.of k.val)))))).topologicalClosure := by
  simpa only [freeGroupFixedCStar, ← Set.range_comp, Function.comp_def] using
    starAlgEquiv_map_closed_adjoin e (Set.range (fun k : {k : ι // k ≠ i} =>
      reducedInclusion (FreeGroup ι) (regularElement (FreeGroup.of k.val))))

theorem freeGroupCyclicCStar_map :
    (freeGroupCyclicCStar i).map (e : _ →⋆ₐ[ℂ] C) =
      (StarAlgebra.adjoin ℂ ({e (reducedInclusion (FreeGroup ι)
        (regularElement (FreeGroup.of i)))} : Set C)).topologicalClosure := by
  simpa only [freeGroupCyclicCStar, Set.image_singleton] using
    starAlgEquiv_map_closed_adjoin e
      ({reducedInclusion (FreeGroup ι) (regularElement (FreeGroup.of i))} : Set _)

end CStarAbsorption
