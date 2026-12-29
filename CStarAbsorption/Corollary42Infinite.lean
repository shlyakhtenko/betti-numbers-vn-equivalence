import CStarAbsorption.JointHaarFreeGroupSpatial

/-! The infinite-family free-factor isomorphism in Corollary 4.2. -/
namespace CStarAbsorption
open Complementation
open scoped ComplexOrder CStarAlgebra

variable {C : Type*} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  {J ι : Type} [Countable J] [Infinite J] [DecidableEq ι] [Countable ι]
  (k : reducedGroupAlgebra (FreeGroup ι) →⋆ₐ[ℂ] C) (X : J → C)
  (ψ : FaithfulTracialState C)
  (hk : ∀ a, ψ.positiveMap (k a) = canonicalTrace (FreeGroup ι) a)
  (hx : ∀ j, HasStandardSemicircleMoments ψ.positiveMap.toLinearMap (X j))
  (hf : FreeFactorFamily (fun a =>
    (indexedFamilyFactorAlgebra k.range X a).toSubalgebra) ψ.positiveMap.toLinearMap)
  (hgen : (StarAlgebra.adjoin ℂ ((k.range : Set C) ∪ Set.range X)).topologicalClosure = ⊤)
  (i j : ι) (hij : i ≠ j)

include k X ψ hk hx hf hgen hij in
theorem freeGroup_infinite_semicircular_family_spatial_isomorphism :
    ∃ W : GroupHilbert (FreeGroup ι) ≃ₗᵢ[ℂ] GroupHilbert (FreeGroup ℕ),
    ∃ E : (groupVonNeumannAlgebra (FreeGroup ι)).toStarSubalgebra ≃⋆ₐ[ℂ]
      (groupVonNeumannAlgebra (FreeGroup ℕ)).toStarSubalgebra,
      W (groupDelta 1) = groupDelta 1 ∧
      (∀ a, (E a).val = W.conjStarAlgEquiv a.val) ∧
      (∀ a, inner ℂ (groupDelta 1) ((E a).val (groupDelta 1)) =
        inner ℂ (groupDelta 1) (a.val (groupDelta 1))) ∧
      Continuous (spatialWOT W) ∧ Continuous (spatialWOT W.symm) := by
  obtain ⟨U, hU, hUr, _, _⟩ :=
    freeGroup_semicircular_family_spatial_comparison k X ψ hk hx hf hgen i j hij
  exact
    let e := (jointHaarFreeGroupNatEquiv ι J).symm
    let V := jointHaarReindexedSpatial k X ψ hx hk hf hgen e
    let hV := jointHaarReindexedSpatial_vacuum k X ψ hx hk hf hgen e
    let ES := operatorSubalgebraEquivOfImage U.conjStarAlgEquiv
      (groupVonNeumannAlgebra (FreeGroup ι)).toStarSubalgebra (faithfulGNSAmbient ψ) hUr
    let ET := jointHaarReindexedAmbientEquiv k X ψ hx hk hf hgen e
    let W := U.trans V.symm
    let E := ES.trans ET.symm
    let hW : W (groupDelta 1) = groupDelta 1 :=
      (congrArg V.symm hU).trans
        ((congrArg V.symm hV).symm.trans (V.symm_apply_apply (groupDelta 1)))
    let hE : ∀ a, (E a).val = W.conjStarAlgEquiv a.val :=
      fun a => spatialComparison_symm_apply ET V (fun _ => rfl) (ES a)
    ⟨W, E, hW, hE, spatialComparison_state E W hE _ _ hW,
      spatialWOT_continuous W, spatialWOT_continuous W.symm⟩

end CStarAbsorption
