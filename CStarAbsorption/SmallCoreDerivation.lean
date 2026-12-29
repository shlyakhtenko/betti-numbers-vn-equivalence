import CStarAbsorption.CorrectedWitness
import CStarAbsorption.SmallCocycleData

/-! # Arbitrarily small corrected derivations on the group polynomial core -/
namespace CStarAbsorption
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

theorem corrected_bounds_strict (Q M R A ρ T ε : ℝ)
    (hQ : Q ≤ 8*A*ρ) (hM : M ≤ 16*A*ρ) (hR : R ≤ ε/2+T)
    (hsize : 16*A*ρ < ε/2) (herror : T < ε/2) (hε : 0 < ε) :
    Q < ε ∧ M < ε ∧ R < ε := by
  exact ⟨by nlinarith, by nlinarith, by linarith⟩

attribute [local irreducible] reducedPolynomialCore

theorem exists_small_core_coboundary {ι : Type*} [DecidableEq ι]
    (a b : ι) (hab : a ≠ b) (ε : ℝ) (hε : 0 < ε) :
    ∃ (x : FreeGroup ι →₀ ℝ) (K : CoarseTensor (reducedPolynomialCore (FreeGroup ι)))
      (ξ : reducedPolynomialCore (FreeGroup ι)),
      coarseDerivationIsReal _ (finiteCoboundaryKernelDerivation a x K) ∧
      IsCoarseConjugateVariable _ (polynomialCoreTrace (FreeGroup ι))
        (finiteCoboundaryKernelDerivation a x K) ξ ∧
      rowColumnSize (FreeGroup ι)
        (representedCoreDerivative (finiteCoboundaryKernelDerivation a x K)
          (polynomialRegular (FreeGroup.of a))) < ε ∧
      rowColumnSize (FreeGroup ι)
        (representedCoreDerivative (finiteCoboundaryKernelDerivation a x K) ξ - 1) < ε ∧
      coarseDagger _ (finiteDiagonalTensor (FreeGroup ι) x * K) =
        -(finiteDiagonalTensor (FreeGroup ι) x * K) ∧
      rowColumnSize (FreeGroup ι)
        (coarseTensorMap (reducedPolynomialCore (FreeGroup ι)).subtype.toLinearMap
          (finiteDiagonalTensor (FreeGroup ι) x * K)) < ε :=
  let H := exists_scalar_and_small_cocycle_data a b hab ε hε
  let q := Classical.choose H
  let Hc := Classical.choose_spec H
  let c := Classical.choose Hc
  let Hp := Classical.choose_spec Hc
  let p := Classical.choose Hp
  let Hx := Classical.choose_spec Hp
  let x := Classical.choose Hx
  let Hw := Classical.choose_spec Hx
  let w := Classical.choose Hw
  let hs := Classical.choose_spec Hw
  let ht := hs.2.2.2.2.2
  let HC := exists_quantitative_corrected_coboundary a x w
    (freeGroup_nontrivial_infiniteOrder w hs.2.2.2.2.1) _ ht.1 rfl
    q hs.2.2.1 hs.2.2.2.1 c hs.1 p hs.2.1 (ε/2) ht.2.2.2.le
  let d := Classical.choose HC
  let hd := Classical.choose_spec HC
  let hpkg := hd.2.2.2.2.2
  let hprops := hpkg.2.2
  let hsmall := corrected_bounds_strict _ _ _ _ _ _ ε
    hprops.2.2.1 hprops.2.2.2 hpkg.2.1 ht.2.1 ht.2.2.1 hε
  ⟨x, polynomialTensorSynthesis w (laurentKernelCoefficients d), polynomialKernelMarginal w q,
    hprops.2.1, hpkg.1, hsmall.2.1, hsmall.2.2, hprops.1, hsmall.1⟩

end CStarAbsorption
