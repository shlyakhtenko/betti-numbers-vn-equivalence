import CStarAbsorption.ScalarCoefficientData

namespace CStarAbsorption
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000
attribute [local irreducible] reducedPolynomialCore

theorem exists_corrected_coefficient_conjugate_of_norm {ι : Type*} [DecidableEq (FreeGroup ι)]
    (v : ι → FreeGroup ι →₀ ℝ) (w : FreeGroup ι) (hw : orderOf w = 0)
    (θ : ℝ) (hθ : θ < 1/4)
    (hnorm : ‖realFiniteVector (FreeGroup ι)
      (finiteSupportFreeCocycle v w - Finsupp.single 1 1)‖ ≤ θ)
    (q : torusCharacterAlgebra) (hr : ∀ z, (q.val z).im = 0)
    (ha : ∀ z, q.val z.swap = -q.val z)
    (c : (ℤ × ℤ) →₀ ℂ) (hc : bundledCharacterSynthesis c = q) :
    ∃ d : (ℤ × ℤ) →₀ ℂ,
      (∀ z, ((bundledCharacterSynthesis d).val z).im = 0) ∧
      (∀ z, (bundledCharacterSynthesis d).val z.swap = -(bundledCharacterSynthesis d).val z) ∧
      weightedCharacterMarginal (cyclicCoefficientRestriction w hw (finiteSupportFreeCocycle v w))
        (bundledCharacterSynthesis d) = characterMarginal q.val ∧
      torusCoefficientMass (d-c) ≤ 4*θ*torusCoefficientMass c ∧
      torusCoefficientMass d ≤ 2*torusCoefficientMass c ∧
      IsCoarseConjugateVariable _ (polynomialCoreTrace (FreeGroup ι))
        (coarseDerivationRightMul _ (finiteCocycleCoreDerivation v)
          (polynomialTensorSynthesis w (laurentKernelCoefficients d)))
        (polynomialKernelMarginal w q) :=
  exists_corrected_coefficient_conjugate v w hw θ hθ
    (cyclicCoefficientRestriction_zero_bound w hw (finiteSupportFreeCocycle v w) θ
      ((realFiniteVector_delta_distance (finiteSupportFreeCocycle v w)).symm.le.trans hnorm))
    (cyclicCoefficientRestriction_nonzero_bound w hw (finiteSupportFreeCocycle v w) θ
      ((realFiniteVector_delta_distance (finiteSupportFreeCocycle v w)).symm.le.trans hnorm))
    q hr ha c hc

theorem exists_corrected_coefficient_conjugate_residual {ι : Type*} [DecidableEq (FreeGroup ι)]
    (v : ι → FreeGroup ι →₀ ℝ) (w : FreeGroup ι) (hw : orderOf w = 0)
    (θ : ℝ) (hθ : θ < 1/4)
    (hnorm : ‖realFiniteVector (FreeGroup ι)
      (finiteSupportFreeCocycle v w - Finsupp.single 1 1)‖ = θ)
    (q : torusCharacterAlgebra) (hr : ∀ z, (q.val z).im = 0)
    (ha : ∀ z, q.val z.swap = -q.val z)
    (c : (ℤ × ℤ) →₀ ℂ) (hc : bundledCharacterSynthesis c = q)
    (p : ℤ →₀ ℂ) (hp : circleCharacterSynthesis p = characterMarginal q.val)
    (ε : ℝ) (hε : rowColumnSize (FreeGroup ι)
      (representedCoreDerivative (coarseInnerDerivation _ (polynomialTensorSynthesis w c))
        (polynomialKernelMarginal w q) - 1) ≤ ε) :
    ∃ d : (ℤ × ℤ) →₀ ℂ,
      (∀ z, ((bundledCharacterSynthesis d).val z).im = 0) ∧
      (∀ z, (bundledCharacterSynthesis d).val z.swap = -(bundledCharacterSynthesis d).val z) ∧
      weightedCharacterMarginal (cyclicCoefficientRestriction w hw (finiteSupportFreeCocycle v w))
        (bundledCharacterSynthesis d) = characterMarginal q.val ∧
      torusCoefficientMass (d-c) ≤ 4*θ*torusCoefficientMass c ∧
      torusCoefficientMass d ≤ 2*torusCoefficientMass c ∧
      IsCoarseConjugateVariable _ (polynomialCoreTrace (FreeGroup ι))
        (coarseDerivationRightMul _ (finiteCocycleCoreDerivation v)
          (polynomialTensorSynthesis w (laurentKernelCoefficients d)))
        (polynomialKernelMarginal w q) ∧
      rowColumnSize (FreeGroup ι)
        (representedCoreDerivative
          (coarseDerivationRightMul _ (finiteCocycleCoreDerivation v)
            (polynomialTensorSynthesis w (laurentKernelCoefficients d)))
          (polynomialKernelMarginal w q) - 1) ≤
        ε + (8*torusCoefficientMass c*(∑ n ∈ p.support, ‖p n‖ * (n.natAbs : ℝ)) +
          16*torusCoefficientMass c*‖characterMarginal q.val‖)*θ :=
  (exists_corrected_coefficient_conjugate_of_norm v w hw θ hθ hnorm.le q hr ha c hc).elim
    (fun d hd => ⟨d, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1,
      hd.2.2.2.2.2,
      corrected_cocycle_residual_bound v w d c p q hp θ (torusCoefficientMass c) ε
        hnorm hd.2.2.2.2.1 hd.2.2.2.1 hε⟩)

theorem corrected_laurent_mass_bound (d c : (ℤ × ℤ) →₀ ℂ)
    (hd : torusCoefficientMass d ≤ 2*torusCoefficientMass c) :
    torusCoefficientMass (laurentKernelCoefficients d) ≤ 4*torusCoefficientMass c :=
  (laurentKernelCoefficients_mass_le d).trans
    ((mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring))

theorem corrected_coboundary_kernel_properties {ι : Type*} [DecidableEq (FreeGroup ι)]
    (i : ι) (x : FreeGroup ι →₀ ℝ) (w : FreeGroup ι) (hw : orderOf w = 0)
    (d c : (ℤ × ℤ) →₀ ℂ)
    (hr : ∀ z, ((bundledCharacterSynthesis d).val z).im = 0)
    (ha : ∀ z, (bundledCharacterSynthesis d).val z.swap = -(bundledCharacterSynthesis d).val z)
    (hd : torusCoefficientMass d ≤ 2*torusCoefficientMass c) :
    let K := polynomialTensorSynthesis w (laurentKernelCoefficients d)
    let Q := finiteDiagonalTensor (FreeGroup ι) x * K
    coarseDagger _ Q = -Q ∧
      coarseDerivationIsReal _ (finiteCoboundaryKernelDerivation i x K) ∧
      rowColumnSize (FreeGroup ι)
        (coarseTensorMap (reducedPolynomialCore (FreeGroup ι)).subtype.toLinearMap Q) ≤
          8*torusCoefficientMass c*‖realFiniteVector (FreeGroup ι) x‖ ∧
      rowColumnSize (FreeGroup ι)
        (coarseTensorMap (reducedPolynomialCore (FreeGroup ι)).subtype.toLinearMap
          ((finiteCoboundaryKernelDerivation i x K).toLinearMap (polynomialRegular (FreeGroup.of i)))) ≤
          16*torusCoefficientMass c*‖realFiniteVector (FreeGroup ι) x‖ :=
  ⟨finiteDiagonalTensor_mul_skew x _ (polynomialLaurentSynthesis_skew w hw d hr ha),
    polynomialLaurentSynthesis_coboundary_real i x w hw d hr ha,
    finiteCoboundary_polynomial_kernel_bounds i x w (laurentKernelCoefficients d)
      (torusCoefficientMass c) (corrected_laurent_mass_bound d c hd)⟩

theorem exists_quantitative_corrected_coboundary {ι : Type*} [DecidableEq (FreeGroup ι)]
    (i : ι) (x : FreeGroup ι →₀ ℝ) (w : FreeGroup ι) (hw : orderOf w = 0)
    (θ : ℝ) (hθ : θ < 1/4)
    (hnorm : ‖realFiniteVector (FreeGroup ι)
      (finiteSupportFreeCocycle (finiteCoboundaryGeneratorData i x) w - Finsupp.single 1 1)‖ = θ)
    (q : torusCharacterAlgebra) (hr : ∀ z, (q.val z).im = 0)
    (ha : ∀ z, q.val z.swap = -q.val z)
    (c : (ℤ × ℤ) →₀ ℂ) (hc : bundledCharacterSynthesis c = q)
    (p : ℤ →₀ ℂ) (hp : circleCharacterSynthesis p = characterMarginal q.val)
    (ε : ℝ) (hε : rowColumnSize (FreeGroup ι)
      (representedCoreDerivative (coarseInnerDerivation _ (polynomialTensorSynthesis w c))
        (polynomialKernelMarginal w q) - 1) ≤ ε) :
    ∃ d : (ℤ × ℤ) →₀ ℂ,
      (∀ z, ((bundledCharacterSynthesis d).val z).im = 0) ∧
      (∀ z, (bundledCharacterSynthesis d).val z.swap = -(bundledCharacterSynthesis d).val z) ∧
      weightedCharacterMarginal (cyclicCoefficientRestriction w hw (finiteSupportFreeCocycle (finiteCoboundaryGeneratorData i x) w))
        (bundledCharacterSynthesis d) = characterMarginal q.val ∧
      torusCoefficientMass (d-c) ≤ 4*θ*torusCoefficientMass c ∧
      torusCoefficientMass d ≤ 2*torusCoefficientMass c ∧
      IsCoarseConjugateVariable _ (polynomialCoreTrace (FreeGroup ι))
        (coarseDerivationRightMul _ (finiteCocycleCoreDerivation (finiteCoboundaryGeneratorData i x))
          (polynomialTensorSynthesis w (laurentKernelCoefficients d)))
        (polynomialKernelMarginal w q) ∧
      rowColumnSize (FreeGroup ι)
        (representedCoreDerivative
          (coarseDerivationRightMul _ (finiteCocycleCoreDerivation (finiteCoboundaryGeneratorData i x))
            (polynomialTensorSynthesis w (laurentKernelCoefficients d)))
          (polynomialKernelMarginal w q) - 1) ≤
        ε + (8*torusCoefficientMass c*(∑ n ∈ p.support, ‖p n‖ * (n.natAbs : ℝ)) +
          16*torusCoefficientMass c*‖characterMarginal q.val‖)*θ ∧
      (let K := polynomialTensorSynthesis w (laurentKernelCoefficients d)
    let Q := finiteDiagonalTensor (FreeGroup ι) x * K
    coarseDagger _ Q = -Q ∧
      coarseDerivationIsReal _ (finiteCoboundaryKernelDerivation i x K) ∧
      rowColumnSize (FreeGroup ι)
        (coarseTensorMap (reducedPolynomialCore (FreeGroup ι)).subtype.toLinearMap Q) ≤
          8*torusCoefficientMass c*‖realFiniteVector (FreeGroup ι) x‖ ∧
      rowColumnSize (FreeGroup ι)
        (coarseTensorMap (reducedPolynomialCore (FreeGroup ι)).subtype.toLinearMap
          ((finiteCoboundaryKernelDerivation i x K).toLinearMap (polynomialRegular (FreeGroup.of i)))) ≤
          16*torusCoefficientMass c*‖realFiniteVector (FreeGroup ι) x‖) :=
  (exists_corrected_coefficient_conjugate_residual (finiteCoboundaryGeneratorData i x)
    w hw θ hθ hnorm q hr ha c hc p hp ε hε).elim (fun d hd =>
      ⟨d, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1,
        hd.2.2.2.2.2.1, hd.2.2.2.2.2.2,
        corrected_coboundary_kernel_properties i x w hw d c hd.1 hd.2.1 hd.2.2.2.2.1⟩)

end CStarAbsorption
