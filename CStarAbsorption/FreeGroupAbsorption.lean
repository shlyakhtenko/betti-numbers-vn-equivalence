import CStarAbsorption.RelativeSmallCoreData
import CStarAbsorption.PolynomialCoreGeneration
import CStarAbsorption.ConcreteIsomorphismSequence

/-! # Relative absorption for the free-group coefficient model -/
namespace CStarAbsorption
open MulOpposite Filter
open scoped TensorProduct Topology
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

theorem coarseTensorMap_sub_one {A B : Type*} [Ring A] [Algebra ℂ A]
    [Ring B] [Algebra ℂ B] (ρ : A →ₐ[ℂ] B) (U : CoarseTensor A) :
    coarseTensorMap ρ.toLinearMap (U - (1 : A) ⊗ₜ[ℂ] op (1 : A)) =
      coarseTensorMap ρ.toLinearMap U - 1 := by
  rw [map_sub, coarseTensorMap_tmul]
  simp only [AlgHom.toLinearMap_apply, map_one, MulOpposite.op_one,
    Algebra.TensorProduct.one_def]

attribute [local irreducible] reducedPolynomialCore

theorem freeGroup_relative_absorption {ι : Type} [DecidableEq ι]
    (i j : ι) (hij : i ≠ j) :
    RelativeNormCAAPWithImplementation (extensionState (FreeGroup ι))
      (concreteCoefficientAlgebra (FreeGroup ι))
      (representedCoefficientClosure (FreeGroup ι) (reducedPolynomialCore (FreeGroup ι)).subtype
        (StarAlgebra.adjoin ℂ
          (Set.range (fun k : {k : ι // k ≠ i} => polynomialRegular (FreeGroup.of k.val)))))
      (representedCoefficientClosure (FreeGroup ι) (reducedPolynomialCore (FreeGroup ι)).subtype
        (StarAlgebra.adjoin ℂ ({polynomialRegular (FreeGroup.of i)} : Set _))) :=
  concreteAbsorptionCriterion_withImplementation (FreeGroup ι)
    (reducedPolynomialCore (FreeGroup ι)).subtype (reducedPolynomialCore_dense (FreeGroup ι))
    (StarAlgebra.adjoin ℂ
      (Set.range (fun k : {k : ι // k ≠ i} => polynomialRegular (FreeGroup.of k.val))))
    (StarAlgebra.adjoin ℂ ({polynomialRegular (FreeGroup.of i)} : Set _))
    {polynomialRegular (FreeGroup.of i)} (Set.finite_singleton _)
    (freePolynomialCore_relative_generation i)
    (fun ε hε =>
      let H := exists_relative_small_core_data i j hij ε hε
      let D := Classical.choose H
      let Hξ := Classical.choose_spec H
      let ξ := Classical.choose Hξ
      let HQ := Classical.choose_spec Hξ
      let Q := Classical.choose HQ
      let h := Classical.choose_spec HQ
      ⟨D, ξ, Q, h.1, h.2.1, h.2.2.1,
        (fun _ ha => (Set.mem_singleton_iff.mp ha).symm ▸ h.2.2.2.1),
        (congrArg (fun U => rowColumnSize (FreeGroup ι) U < ε)
          (coarseTensorMap_sub_one (reducedPolynomialCore (FreeGroup ι)).subtype.toAlgHom
            (D.toLinearMap ξ))).mpr h.2.2.2.2.1,
        h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩)

theorem freeGroup_absorption_isomorphism_sequence {ι : Type} [DecidableEq ι] [Countable ι]
    (i j : ι) (hij : i ≠ j) :
    ∃ Φ : ℕ → reducedGroupAlgebra (FreeGroup ι) ≃⋆ₐ[ℂ] extensionAlgebra (FreeGroup ι),
    ∃ U : ℕ → extensionAlgebra (FreeGroup ι),
      (∀ n b, extensionState (FreeGroup ι) (Φ n b) = canonicalTrace (FreeGroup ι) b) ∧
      (∀ n b, reducedInclusion (FreeGroup ι) b ∈
        representedCoefficientClosure (FreeGroup ι) (reducedPolynomialCore (FreeGroup ι)).subtype
          (StarAlgebra.adjoin ℂ
            (Set.range (fun k : {k : ι // k ≠ i} => polynomialRegular (FreeGroup.of k.val)))) →
        Φ n b = reducedInclusion (FreeGroup ι) b) ∧
      (∀ b, Tendsto (fun n => Φ n b) atTop (𝓝 (reducedInclusion (FreeGroup ι) b))) ∧
      (∀ n, star (U n) * U n = 1 ∧ U n * star (U n) = 1) ∧
      Tendsto U atTop (𝓝 1) ∧
      (∀ n b, reducedInclusion (FreeGroup ι) b ∈
        representedCoefficientClosure (FreeGroup ι) (reducedPolynomialCore (FreeGroup ι)).subtype
          (StarAlgebra.adjoin ℂ ({polynomialRegular (FreeGroup.of i)} : Set _)) →
        Φ n b = U n * reducedInclusion (FreeGroup ι) b * star (U n)) := by
  letI := freeGroup_countable ι
  exact concrete_isomorphism_sequence (FreeGroup ι) _ _ (freeGroup_relative_absorption i j hij)

end CStarAbsorption
