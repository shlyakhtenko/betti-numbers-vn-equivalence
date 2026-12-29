import CStarAbsorption.JointHaarOrbitDensity
import Complementation.Operator.RegularAction

/-! Spatial identification of the actual joint Haar action with the regular group action. -/
namespace CStarAbsorption
open Complementation
open scoped ComplexOrder CStarAlgebra
variable {C J : Type*} {G : Type} [Group G] [CStarAlgebra C]
  [PartialOrder C] [StarOrderedRing C]
  (k : reducedGroupAlgebra G →⋆ₐ[ℂ] C) (X : J → C) (ψ : FaithfulTracialState C)
  (hk : ∀ b, ψ.positiveMap (k b) = canonicalTrace G b)
  (hx : ∀ j, HasStandardSemicircleMoments ψ.positiveMap.toLinearMap (X j))
  (hf : FreeFactorFamily (fun a =>
    (indexedFamilyFactorAlgebra k.range X a).toSubalgebra) ψ.positiveMap.toLinearMap)
  (hgen : (StarAlgebra.adjoin ℂ ((k.range : Set C) ∪ Set.range X)).topologicalClosure = ⊤)

noncomputable def jointHaarRegularEquivalence :
    GroupHilbert (Monoid.CoprodI (haarFactorGroup G J)) ≃ₗᵢ[ℂ]
      TraceHilbert (faithfulTraceOfState ψ) :=
  (groupHilbertBasis _).repr.trans (jointHaarOrbitBasis k X ψ hk hx hf hgen).repr.symm

theorem jointHaarRegularEquivalence_delta (g : Monoid.CoprodI (haarFactorGroup G J)) :
    jointHaarRegularEquivalence k X ψ hk hx hf hgen (groupDelta g) =
      jointHaarOrbit k X ψ hx g := by
  classical
  change (jointHaarOrbitBasis k X ψ hk hx hf hgen).repr.symm
    ((groupHilbertBasis _).repr (groupHilbertBasis _ g)) = _
  rw [HilbertBasis.repr_self, HilbertBasis.repr_symm_single, jointHaarOrbitBasis_apply]

theorem jointHaarRegularEquivalence_vacuum :
    jointHaarRegularEquivalence k X ψ hk hx hf hgen (groupDelta 1) =
      traceHilbertInclusion (faithfulTraceOfState ψ) 1 :=
  (jointHaarRegularEquivalence_delta k X ψ hk hx hf hgen 1).trans
    (jointHaarOrbit_one k X ψ hx)

theorem jointHaarRegularEquivalence_intertwines (g : Monoid.CoprodI (haarFactorGroup G J)) :
    (jointHaarRegularEquivalence k X ψ hk hx hf hgen).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (leftRegularOperator g) =
      (traceHilbertRepresentation ψ (jointHaarRepresentation k X ψ hx g)).comp
        (jointHaarRegularEquivalence k X ψ hk hx hf hgen).toContinuousLinearEquiv.toContinuousLinearMap := by
  apply ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr (groupDelta_dense_span _))
  rintro _ ⟨h, rfl⟩
  change jointHaarRegularEquivalence k X ψ hk hx hf hgen (leftRegular g (groupDelta h)) =
    traceHilbertRepresentation ψ (jointHaarRepresentation k X ψ hx g)
      (jointHaarRegularEquivalence k X ψ hk hx hf hgen (groupDelta h))
  rw [leftRegular_delta, jointHaarRegularEquivalence_delta, jointHaarRegularEquivalence_delta,
    jointHaarOrbit_shift]

theorem jointHaarRegularEquivalence_conj (g : Monoid.CoprodI (haarFactorGroup G J)) :
    (jointHaarRegularEquivalence k X ψ hk hx hf hgen).conjStarAlgEquiv (leftRegularOperator g) =
      traceHilbertRepresentation ψ (jointHaarRepresentation k X ψ hx g) := by
  apply ContinuousLinearMap.ext
  intro ξ
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  have h := DFunLike.congr_fun (jointHaarRegularEquivalence_intertwines k X ψ hk hx hf hgen g)
    ((jointHaarRegularEquivalence k X ψ hk hx hf hgen).symm ξ)
  simpa only [ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.apply_symm_apply] using h

noncomputable def jointHaarGroupAlgebra :
    StarSubalgebra ℂ (TraceHilbert (faithfulTraceOfState ψ) →L[ℂ]
      TraceHilbert (faithfulTraceOfState ψ)) :=
  StarAlgebra.adjoin ℂ (Set.range
    (fun g => traceHilbertRepresentation ψ (jointHaarRepresentation k X ψ hx g)))

theorem jointHaarRegularEquivalence_image_groupAlgebra :
    (jointHaarRegularEquivalence k X ψ hk hx hf hgen).conjStarAlgEquiv ''
        (groupStarAlgebra (Monoid.CoprodI (haarFactorGroup G J)) : Set _) =
      (jointHaarGroupAlgebra k X ψ hx : Set _) := by
  let f : (GroupHilbert (Monoid.CoprodI (haarFactorGroup G J)) →L[ℂ]
      GroupHilbert (Monoid.CoprodI (haarFactorGroup G J))) →⋆ₐ[ℂ]
      (TraceHilbert (faithfulTraceOfState ψ) →L[ℂ] TraceHilbert (faithfulTraceOfState ψ)) :=
    (jointHaarRegularEquivalence k X ψ hk hx hf hgen).conjStarAlgEquiv
  change ((groupStarAlgebra (Monoid.CoprodI (haarFactorGroup G J))).map f :
    Set (TraceHilbert (faithfulTraceOfState ψ) →L[ℂ] TraceHilbert (faithfulTraceOfState ψ))) = _
  rw [groupStarAlgebra, StarAlgHom.map_adjoin]
  have he : (fun g => f (leftRegularOperator g)) =
      (fun g => traceHilbertRepresentation ψ (jointHaarRepresentation k X ψ hx g)) :=
    funext (jointHaarRegularEquivalence_conj k X ψ hk hx hf hgen)
  simp only [← Set.range_comp, Function.comp_def, he, jointHaarGroupAlgebra]

theorem jointHaarRegularEquivalence_image_groupVonNeumann :
    (jointHaarRegularEquivalence k X ψ hk hx hf hgen).conjStarAlgEquiv ''
        (groupVonNeumannAlgebra (Monoid.CoprodI (haarFactorGroup G J)) : Set _) =
      (operatorBicommutant (jointHaarGroupAlgebra k X ψ hx) : Set _) :=
  spatial_image_bicommutant (jointHaarRegularEquivalence k X ψ hk hx hf hgen) _ _
    (jointHaarRegularEquivalence_image_groupAlgebra k X ψ hk hx hf hgen)

noncomputable def jointHaarGroupVonNeumannEquiv :
    (groupVonNeumannAlgebra (Monoid.CoprodI (haarFactorGroup G J))).toStarSubalgebra ≃⋆ₐ[ℂ]
      (operatorBicommutant (jointHaarGroupAlgebra k X ψ hx)).toStarSubalgebra :=
  operatorSubalgebraEquivOfImage
    (jointHaarRegularEquivalence k X ψ hk hx hf hgen).conjStarAlgEquiv _ _
    (jointHaarRegularEquivalence_image_groupVonNeumann k X ψ hk hx hf hgen)

theorem jointHaarRegularEquivalence_wot_continuous :
    Continuous (spatialWOT (jointHaarRegularEquivalence k X ψ hk hx hf hgen)) ∧
      Continuous (spatialWOT (jointHaarRegularEquivalence k X ψ hk hx hf hgen).symm) :=
  ⟨spatialWOT_continuous _, spatialWOT_continuous _⟩

theorem jointHaarGroupVonNeumannEquiv_state
    (a : (groupVonNeumannAlgebra (Monoid.CoprodI (haarFactorGroup G J))).toStarSubalgebra) :
    inner ℂ (traceHilbertInclusion (faithfulTraceOfState ψ) 1)
      ((jointHaarGroupVonNeumannEquiv k X ψ hk hx hf hgen a :
        TraceHilbert (faithfulTraceOfState ψ) →L[ℂ] TraceHilbert (faithfulTraceOfState ψ))
        (traceHilbertInclusion (faithfulTraceOfState ψ) 1)) =
      inner ℂ (groupDelta 1) ((a : GroupHilbert (Monoid.CoprodI (haarFactorGroup G J)) →L[ℂ]
        GroupHilbert (Monoid.CoprodI (haarFactorGroup G J))) (groupDelta 1)) :=
  spatialBicommutantEquiv_vacuum_state (jointHaarRegularEquivalence k X ψ hk hx hf hgen) _ _
    (jointHaarRegularEquivalence_image_groupAlgebra k X ψ hk hx hf hgen) _ _
    (jointHaarRegularEquivalence_vacuum k X ψ hk hx hf hgen) a

end CStarAbsorption
