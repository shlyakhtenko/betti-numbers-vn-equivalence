import CStarAbsorption.GroupBicommutantIdentification
import CStarAbsorption.FaithfulGNSAAP
import CStarAbsorption.StandardSemicircleCalculus
import CStarAbsorption.SpatialComparisonEstimates

/-! Spatial comparison of a trace-preserving group C*-realization and its faithful GNS space. -/
namespace CStarAbsorption
open Complementation
open scoped ComplexOrder
variable {C : Type*} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]

theorem group_trace_spatial_comparison (G : Type) [Group G]
    (ψ : FaithfulTracialState C) (φ : reducedGroupAlgebra G ≃⋆ₐ[ℂ] C)
    (hφ : ∀ a, ψ.positiveMap (φ a) = canonicalTrace G a) :
    ∃ W : GroupHilbert G ≃ₗᵢ[ℂ] TraceHilbert (faithfulTraceOfState ψ),
      W (groupDelta (1 : G)) = traceHilbertInclusion (faithfulTraceOfState ψ) 1 ∧
      W.conjStarAlgEquiv '' (groupVonNeumannAlgebra G : Set _) =
        (faithfulGNSAmbient ψ : Set _) ∧
      Continuous (spatialWOT W) ∧ Continuous (spatialWOT W.symm) := by
  let hs : ∀ a, inner ℂ (traceHilbertInclusion (faithfulTraceOfState ψ) 1)
      (traceHilbertRepresentation ψ (φ a)
        (traceHilbertInclusion (faithfulTraceOfState ψ) 1)) =
      inner ℂ (groupDelta (1 : G)) (a.val (groupDelta (1 : G))) :=
    fun a => (traceHilbertRepresentation_state ψ (φ a)).trans (hφ a)
  let hi := cyclicComparison_inner_of_state φ (groupDelta (1 : G))
    (traceHilbertInclusion (faithfulTraceOfState ψ) 1)
    (reducedGroupAlgebra G).subtype (traceHilbertRepresentation ψ) hs
  exact
    let W := cyclicComparison φ (reducedGroupAlgebra G).subtype.toAlgHom
      (traceHilbertRepresentation ψ).toAlgHom (groupDelta (1 : G))
      (traceHilbertInclusion (faithfulTraceOfState ψ) 1)
      (reducedGroupRepresentation_cyclic G) (traceHilbertRepresentation_cyclic ψ) hi
    let hr := cyclicComparison_image_range φ (reducedGroupAlgebra G).subtype.toAlgHom
      (traceHilbertRepresentation ψ).toAlgHom (groupDelta (1 : G))
      (traceHilbertInclusion (faithfulTraceOfState ψ) 1)
      (reducedGroupRepresentation_cyclic G) (traceHilbertRepresentation_cyclic ψ) hi
    ⟨W, cyclicComparison_vacuum φ (reducedGroupAlgebra G).subtype.toAlgHom
      (traceHilbertRepresentation ψ).toAlgHom (groupDelta (1 : G))
      (traceHilbertInclusion (faithfulTraceOfState ψ) 1)
      (reducedGroupRepresentation_cyclic G) (traceHilbertRepresentation_cyclic ψ) hi,
      (congrArg (fun S : VonNeumannAlgebra (GroupHilbert G) => W.conjStarAlgEquiv '' (S : Set _))
        (reducedGroupRepresentation_bicommutant G)).symm.trans
        (spatial_image_bicommutant W (reducedGroupAlgebra G).subtype.range
          (traceHilbertRepresentation ψ).range hr),
      spatialWOT_continuous W, spatialWOT_continuous W.symm⟩

theorem freeGroup_semicircular_family_spatial_comparison {J : Type*} [Countable J] {ι : Type} [DecidableEq ι] [Countable ι]
    (k : reducedGroupAlgebra (FreeGroup ι) →⋆ₐ[ℂ] C)
    (X : J → C) (ψ : FaithfulTracialState C)
    (hk : ∀ a, ψ.positiveMap (k a) = canonicalTrace (FreeGroup ι) a)
    (hx : ∀ j, HasStandardSemicircleMoments ψ.positiveMap.toLinearMap (X j))
    (hf : FreeFactorFamily (fun a =>
      (indexedFamilyFactorAlgebra k.range X a).toSubalgebra)
      ψ.positiveMap.toLinearMap)
    (hgen : (StarAlgebra.adjoin ℂ ((k.range : Set C) ∪ Set.range X)).topologicalClosure = ⊤)
    (i j : ι) (hij : i ≠ j) :
    ∃ W : GroupHilbert (FreeGroup ι) ≃ₗᵢ[ℂ] TraceHilbert (faithfulTraceOfState ψ),
      W (groupDelta (1 : FreeGroup ι)) = traceHilbertInclusion (faithfulTraceOfState ψ) 1 ∧
      W.conjStarAlgEquiv '' (groupVonNeumannAlgebra (FreeGroup ι) : Set _) =
        (faithfulGNSAmbient ψ : Set _) ∧
      Continuous (spatialWOT W) ∧ Continuous (spatialWOT W.symm) :=
  match freeGroup_semicircular_family_trace_isomorphism k X ψ hk hx hf hgen i j hij with
  | ⟨φ, hφ⟩ => group_trace_spatial_comparison (FreeGroup ι) ψ φ hφ

theorem group_trace_gns_isomorphism (G : Type) [Group G]
    (ψ : FaithfulTracialState C) (φ : reducedGroupAlgebra G ≃⋆ₐ[ℂ] C)
    (hφ : ∀ a, ψ.positiveMap (φ a) = canonicalTrace G a) :
    ∃ W : GroupHilbert G ≃ₗᵢ[ℂ] TraceHilbert (faithfulTraceOfState ψ),
    ∃ E : (groupVonNeumannAlgebra G).toStarSubalgebra ≃⋆ₐ[ℂ] faithfulGNSAmbient ψ,
      (∀ a, (E a).val = W.conjStarAlgEquiv a.val) ∧
      (∀ a, inner ℂ (traceHilbertInclusion (faithfulTraceOfState ψ) 1)
        ((E a).val (traceHilbertInclusion (faithfulTraceOfState ψ) 1)) =
        inner ℂ (groupDelta (1 : G)) (a.val (groupDelta (1 : G)))) ∧
      Continuous (spatialWOT W) ∧ Continuous (spatialWOT W.symm) :=
  match group_trace_spatial_comparison G ψ φ hφ with
  | ⟨W, hv, hr, hc, hc'⟩ =>
    let E := operatorSubalgebraEquivOfImage W.conjStarAlgEquiv
      (groupVonNeumannAlgebra G).toStarSubalgebra (faithfulGNSAmbient ψ) hr
    ⟨W, E, fun _ => rfl,
      spatialComparison_state E W (fun _ => rfl) (groupDelta (1 : G))
        (traceHilbertInclusion (faithfulTraceOfState ψ) 1) hv, hc, hc'⟩

theorem freeGroup_semicircular_family_gns_isomorphism {J : Type*} [Countable J] {ι : Type} [DecidableEq ι] [Countable ι]
    (k : reducedGroupAlgebra (FreeGroup ι) →⋆ₐ[ℂ] C)
    (X : J → C) (ψ : FaithfulTracialState C)
    (hk : ∀ a, ψ.positiveMap (k a) = canonicalTrace (FreeGroup ι) a)
    (hx : ∀ j, HasStandardSemicircleMoments ψ.positiveMap.toLinearMap (X j))
    (hf : FreeFactorFamily (fun a =>
      (indexedFamilyFactorAlgebra k.range X a).toSubalgebra)
      ψ.positiveMap.toLinearMap)
    (hgen : (StarAlgebra.adjoin ℂ ((k.range : Set C) ∪ Set.range X)).topologicalClosure = ⊤)
    (i j : ι) (hij : i ≠ j) :
    ∃ W : GroupHilbert (FreeGroup ι) ≃ₗᵢ[ℂ] TraceHilbert (faithfulTraceOfState ψ),
    ∃ E : (groupVonNeumannAlgebra (FreeGroup ι)).toStarSubalgebra ≃⋆ₐ[ℂ] faithfulGNSAmbient ψ,
      (∀ a, (E a).val = W.conjStarAlgEquiv a.val) ∧
      (∀ a, inner ℂ (traceHilbertInclusion (faithfulTraceOfState ψ) 1)
        ((E a).val (traceHilbertInclusion (faithfulTraceOfState ψ) 1)) =
        inner ℂ (groupDelta (1 : FreeGroup ι)) (a.val (groupDelta (1 : FreeGroup ι)))) ∧
      Continuous (spatialWOT W) ∧ Continuous (spatialWOT W.symm) :=
  match freeGroup_semicircular_family_trace_isomorphism k X ψ hk hx hf hgen i j hij with
  | ⟨φ, hφ⟩ => group_trace_gns_isomorphism (FreeGroup ι) ψ φ hφ

end CStarAbsorption
