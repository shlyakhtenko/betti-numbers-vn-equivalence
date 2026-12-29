import CStarAbsorption.SemicircleStageCalculus
import CStarAbsorption.RelativeRealizationAlgebras

/-! The one-generator CAAP base in the original faithfully tracial C*-algebra. -/
namespace CStarAbsorption
open Complementation
open scoped ComplexOrder
set_option maxHeartbeats 1600000

theorem semicircularModel_free (G : Type) [Group G] :
    FreeFactorFamily (fun b : Bool => if b then (reducedInclusion G).range.toSubalgebra
      else (semicircularInclusion G).range.toSubalgebra)
      (extensionFaithfulTracialState G).positiveMap.toLinearMap := by
  have h : (fun b : Bool => if b then (reducedInclusion G).range.toSubalgebra
      else (semicircularInclusion G).range.toSubalgebra) =
      (fun b => (modelFactorInclusion G b).range.toSubalgebra) :=
    funext fun b => by cases b <;> rfl
  exact h ▸ modelFactorInclusion_free G

theorem semicircularModel_generation (G : Type) [Group G] :
    (StarAlgebra.adjoin ℂ (Set.range (reducedInclusion G) ∪
      {semicircularInclusion G semicircleComplexCoordinate})).topologicalClosure = ⊤ := by
  have h : semicircularInclusion G semicircleComplexCoordinate = concreteSemicircular G :=
    Subtype.ext (semicircularComplexCalculus_coordinate G)
  rw [h]
  exact concreteCoefficient_semicircular_generates G

theorem freeGroup_actual_relative_caap {ι : Type} [DecidableEq ι]
    {C : Type*} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    (k : reducedGroupAlgebra (FreeGroup ι) →⋆ₐ[ℂ] C)
    (l : C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C) (ψ : FaithfulTracialState C)
    (hk : ∀ a, ψ.positiveMap (k a) = canonicalTrace (FreeGroup ι) a)
    (hl : ∀ f, ψ.positiveMap (l f) = semicircleIntervalComplexIntegral f)
    (hf : FreeFactorFamily (fun b : Bool => if b then k.range.toSubalgebra
      else l.range.toSubalgebra) ψ.positiveMap.toLinearMap)
    (hgen : (StarAlgebra.adjoin ℂ (Set.range k ∪ {l semicircleComplexCoordinate})).topologicalClosure = ⊤)
    (i j : ι) (hij : i ≠ j) :
    RelativeNormCAAPWithImplementation ψ.positiveMap k.range
      (StarAlgebra.adjoin ℂ (Set.range (fun a : {a : ι // a ≠ i} =>
        k (regularElement (FreeGroup.of a.val))))).topologicalClosure
      (StarAlgebra.elemental ℂ (k (regularElement (FreeGroup.of i)))) := by
  obtain ⟨e, ht, he, _⟩ := semicircularFactorExtension_exists
    (reducedInclusion (FreeGroup ι)) (semicircularInclusion (FreeGroup ι)) k l
    (StarAlgEquiv.refl : reducedGroupAlgebra (FreeGroup ι) ≃⋆ₐ[ℂ] _)
    (extensionFaithfulTracialState (FreeGroup ι)) ψ
    (fun a => (extensionState_inclusion a).trans (hk a).symm)
    (semicircularInclusion_state (FreeGroup ι)) hl
    (semicircularModel_free (FreeGroup ι)) hf
    (semicircularModel_generation (FreeGroup ι)) hgen
  have h := relativeNormCAAPWithImplementation_transport e
    (extensionState (FreeGroup ι)) ψ.positiveMap ht
    (concreteCoefficientAlgebra (FreeGroup ι)) (freeGroupFixedCStar i) (freeGroupCyclicCStar i)
    (freeGroup_canonical_relative_absorption i j hij)
  have hr : (concreteCoefficientAlgebra (FreeGroup ι)).map (e : _ →⋆ₐ[ℂ] C) = k.range :=
    factorExtension_map_range (reducedInclusion (FreeGroup ι)) k StarAlgEquiv.refl e he
  have hq : (freeGroupFixedCStar i).map (e : _ →⋆ₐ[ℂ] C) =
      (StarAlgebra.adjoin ℂ (Set.range (fun a : {a : ι // a ≠ i} =>
        k (regularElement (FreeGroup.of a.val))))).topologicalClosure :=
    (freeGroupFixedCStar_map i e).trans
      (congrArg (fun f : {a : ι // a ≠ i} → C =>
        (StarAlgebra.adjoin ℂ (Set.range f)).topologicalClosure)
        (funext fun a => he (regularElement (FreeGroup.of a.val))))
  have hc : (freeGroupCyclicCStar i).map (e : _ →⋆ₐ[ℂ] C) =
      StarAlgebra.elemental ℂ (k (regularElement (FreeGroup.of i))) :=
    (freeGroupCyclicCStar_map i e).trans
      (congrArg (fun x : C => StarAlgebra.elemental ℂ x)
        (he (regularElement (FreeGroup.of i))))
  erw [hr, hq, hc] at h
  exact h

end CStarAbsorption
