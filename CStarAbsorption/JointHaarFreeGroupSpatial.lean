import CStarAbsorption.JointHaarFreeGroup
import CStarAbsorption.GroupTraceSpatialComparison

/-! Spatial and vector-state formulas for the final free-group identifications. -/
namespace CStarAbsorption
open Complementation
open scoped ComplexOrder CStarAlgebra

variable {C : Type*} {G H : Type} [Group G] [Group H] {J : Type}
  [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  (k : reducedGroupAlgebra G →⋆ₐ[ℂ] C) (X : J → C) (ψ : FaithfulTracialState C)
  (hx : ∀ j, HasStandardSemicircleMoments ψ.positiveMap.toLinearMap (X j))
  (hk : ∀ b, ψ.positiveMap (k b) = canonicalTrace G b)
  (hf : FreeFactorFamily (fun a =>
    (indexedFamilyFactorAlgebra k.range X a).toSubalgebra) ψ.positiveMap.toLinearMap)
  (hgen : (StarAlgebra.adjoin ℂ ((k.range : Set C) ∪ Set.range X)).topologicalClosure = ⊤)
  (e : H ≃* Monoid.CoprodI (haarFactorGroup G J))

noncomputable def jointHaarReindexedSpatial :
    GroupHilbert H ≃ₗᵢ[ℂ] TraceHilbert (faithfulTraceOfState ψ) :=
  (groupHilbertCongr e.toEquiv).trans (jointHaarRegularEquivalence k X ψ hk hx hf hgen)

theorem jointHaarReindexedSpatial_vacuum :
    jointHaarReindexedSpatial k X ψ hx hk hf hgen e (groupDelta 1) =
      traceHilbertInclusion (faithfulTraceOfState ψ) 1 := by
  change jointHaarRegularEquivalence k X ψ hk hx hf hgen
    (groupHilbertCongr e.toEquiv (groupDelta 1)) = _
  rw [groupHilbertCongr_delta, show e.toEquiv 1 = 1 from map_one e,
    jointHaarRegularEquivalence_vacuum]

noncomputable def jointHaarReindexedAmbientEquiv :
    (groupVonNeumannAlgebra H).toStarSubalgebra ≃⋆ₐ[ℂ] faithfulGNSAmbient ψ :=
  (groupVonNeumannCongr e).trans (jointHaarAmbientEquiv k X ψ hx hk hf hgen)

theorem jointHaarReindexedAmbientEquiv_apply
    (a : (groupVonNeumannAlgebra H).toStarSubalgebra) :
    (jointHaarReindexedAmbientEquiv k X ψ hx hk hf hgen e a).val =
      (jointHaarReindexedSpatial k X ψ hx hk hf hgen e).conjStarAlgEquiv a.val := rfl

theorem jointHaarReindexedAmbientEquiv_state
    (a : (groupVonNeumannAlgebra H).toStarSubalgebra) :
    inner ℂ (traceHilbertInclusion (faithfulTraceOfState ψ) 1)
      ((jointHaarReindexedAmbientEquiv k X ψ hx hk hf hgen e a).val
        (traceHilbertInclusion (faithfulTraceOfState ψ) 1)) =
      inner ℂ (groupDelta 1) (a.val (groupDelta 1)) :=
  spatialComparison_state (jointHaarReindexedAmbientEquiv k X ψ hx hk hf hgen e)
    (jointHaarReindexedSpatial k X ψ hx hk hf hgen e) (fun _ => rfl) _ _
    (jointHaarReindexedSpatial_vacuum k X ψ hx hk hf hgen e) a

theorem jointHaarReindexedSpatial_wot_continuous :
    Continuous (spatialWOT (jointHaarReindexedSpatial k X ψ hx hk hf hgen e)) ∧
      Continuous (spatialWOT (jointHaarReindexedSpatial k X ψ hx hk hf hgen e).symm) :=
  ⟨spatialWOT_continuous _, spatialWOT_continuous _⟩

end CStarAbsorption
