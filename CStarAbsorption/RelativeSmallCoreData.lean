import CStarAbsorption.SmallCoreDerivation
import CStarAbsorption.DerivationFixedSubalgebra

/-! # Relative small derivation data with a common implementing tensor -/
namespace CStarAbsorption
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000
attribute [local irreducible] reducedPolynomialCore

theorem exists_relative_small_core_data {ι : Type*} [DecidableEq ι]
    (i j : ι) (hij : i ≠ j) (ε : ℝ) (hε : 0 < ε) :
    ∃ (D : CoarseDerivation (reducedPolynomialCore (FreeGroup ι)))
      (ξ : reducedPolynomialCore (FreeGroup ι))
      (Q : CoarseTensor (reducedPolynomialCore (FreeGroup ι))),
      coarseDerivationIsReal _ D ∧
      IsCoarseConjugateVariable _ (polynomialCoreTrace (FreeGroup ι)) D ξ ∧
      (∀ a ∈ StarAlgebra.adjoin ℂ
        (Set.range (fun k : {k : ι // k ≠ i} => polynomialRegular (FreeGroup.of k.val))),
        D.toLinearMap a = 0) ∧
      rowColumnSize (FreeGroup ι)
        (representedCoreDerivative D (polynomialRegular (FreeGroup.of i))) < ε ∧
      rowColumnSize (FreeGroup ι) (representedCoreDerivative D ξ - 1) < ε ∧
      coarseDagger _ Q = -Q ∧
      (∀ a ∈ StarAlgebra.adjoin ℂ ({polynomialRegular (FreeGroup.of i)} : Set _),
        D.toLinearMap a = coarseRight _ Q a - coarseLeft _ a Q) ∧
      rowColumnSize (FreeGroup ι)
        (coarseTensorMap (reducedPolynomialCore (FreeGroup ι)).subtype.toLinearMap Q) < ε :=
  let H := exists_small_core_coboundary i j hij ε hε
  let x := Classical.choose H
  let HK := Classical.choose_spec H
  let K := Classical.choose HK
  let Hξ := Classical.choose_spec HK
  let ξ := Classical.choose Hξ
  let h := Classical.choose_spec Hξ
  ⟨finiteCoboundaryKernelDerivation i x K, ξ, finiteDiagonalTensor (FreeGroup ι) x * K,
    h.1, h.2.1, finiteCoboundaryKernelDerivation_fixed_adjoin i x K,
    h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    finiteCoboundaryKernelDerivation_cyclic i x K, h.2.2.2.2.2⟩

end CStarAbsorption
