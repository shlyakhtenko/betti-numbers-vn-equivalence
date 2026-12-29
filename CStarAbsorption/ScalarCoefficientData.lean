import CStarAbsorption.InnerKernelCorrection

/-! # Finite coefficient data for the scalar residual construction -/
namespace CStarAbsorption
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

theorem bundledCharacterSynthesis_coe (c : (ℤ × ℤ) →₀ ℂ) :
    (bundledCharacterSynthesis c).val = characterSynthesis c := by
  change torusCharacterAlgebra.subtype.toLinearMap
    (∑ p ∈ c.support, c p • bundledTorusCharacter p) = characterSynthesis c
  simp only [map_sum, map_smul]
  rfl

attribute [local irreducible] reducedPolynomialCore

theorem polynomialTensorSynthesis_bundled_map {G : Type*} [Group G] [DecidableEq G]
    (w : G) (hw : orderOf w = 0) (q : torusCharacterAlgebra) (c : (ℤ × ℤ) →₀ ℂ)
    (hc : bundledCharacterSynthesis c = q) :
    coarseTensorMap (reducedPolynomialCore G).subtype.toLinearMap
      (polynomialTensorSynthesis w c) = characterTensorEvaluation w q :=
  (polynomialTensorSynthesis_map w c).trans
    (characterTensorEvaluation_eq w hw q c
      ((bundledCharacterSynthesis_coe c).symm.trans (congrArg Subtype.val hc))).symm

theorem polynomialTensorSynthesis_residual_eq {G : Type*} [Group G] [DecidableEq G]
    (w : G) (hw : orderOf w = 0) (q : torusCharacterAlgebra) (c : (ℤ × ℤ) →₀ ℂ)
    (hc : bundledCharacterSynthesis c = q) :
    rowColumnSize G
      (representedCoreDerivative (coarseInnerDerivation _ (polynomialTensorSynthesis w c))
        (polynomialKernelMarginal w q) - 1) =
    rowColumnSize G
      ((coarseInnerDerivation _ (characterTensorEvaluation w q)).toLinearMap
        (groupCircleCalculus w (characterMarginal q.val)) - 1) :=
  congrArg (fun U : CoarseTensor (reducedGroupAlgebra G) => rowColumnSize G (U-1))
    (polynomialKernel_derivative_map w q (polynomialTensorSynthesis w c)
      (polynomialTensorSynthesis_bundled_map w hw q c hc))

theorem exists_scalar_coefficient_data {G : Type*} [Group G] [DecidableEq G]
    (w : G) (hw : orderOf w = 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ (q : torusCharacterAlgebra) (c : (ℤ × ℤ) →₀ ℂ) (p : ℤ →₀ ℂ),
      bundledCharacterSynthesis c = q ∧
      circleCharacterSynthesis p = characterMarginal q.val ∧
      (∀ z, (q.val z).im = 0) ∧ (∀ z, q.val z.swap = -q.val z) ∧
      rowColumnSize G
        (representedCoreDerivative (coarseInnerDerivation _ (polynomialTensorSynthesis w c))
          (polynomialKernelMarginal w q) - 1) < ε :=
  (exists_character_tensor_small_residual w hw ε hε).elim (fun q hq =>
    (bundledCharacterSynthesis_surjective q).elim (fun c hc =>
      (circleCharacterSynthesis_polynomial_surjective (characterMarginal q.val)
        (characterMarginal_mem q.property)).elim (fun p hp =>
          ⟨q, c, p, hc, hp, hq.1, hq.2.1,
            (polynomialTensorSynthesis_residual_eq w hw q c hc).trans_lt hq.2.2⟩)))

theorem polynomialLaurentSynthesis_map {G : Type*} [Group G] [DecidableEq G]
    (w : G) (hw : orderOf w = 0) (c : (ℤ × ℤ) →₀ ℂ) :
    coarseTensorMap (reducedPolynomialCore G).subtype.toLinearMap
      (polynomialTensorSynthesis w (laurentKernelCoefficients c)) =
        characterTensorEvaluation w (ambientLaurentKernel (bundledCharacterSynthesis c)) :=
  polynomialTensorSynthesis_bundled_map w hw _ _ (laurentKernelCoefficients_synthesis c)

theorem polynomialLaurentSynthesis_skew {G : Type*} [Group G] [DecidableEq G]
    (w : G) (hw : orderOf w = 0) (c : (ℤ × ℤ) →₀ ℂ)
    (hr : ∀ z, ((bundledCharacterSynthesis c).val z).im = 0)
    (ha : ∀ z, (bundledCharacterSynthesis c).val z.swap = -(bundledCharacterSynthesis c).val z) :
    coarseDagger _ (polynomialTensorSynthesis w (laurentKernelCoefficients c)) =
      -polynomialTensorSynthesis w (laurentKernelCoefficients c) := by
  apply coarseTensorMap_reflect_skew (reducedPolynomialCore G).subtype Subtype.val_injective
  exact (congrArg (coarseDagger _) (polynomialLaurentSynthesis_map w hw c)).trans
    ((ambientLaurentKernel_evaluation_skew w hw (bundledCharacterSynthesis c) hr ha).trans
      (congrArg Neg.neg (polynomialLaurentSynthesis_map w hw c).symm))

theorem polynomialKernelMarginal_congr {G : Type*} [Group G]
    (w : G) (q r : torusCharacterAlgebra)
    (h : characterMarginal q.val = characterMarginal r.val) :
    polynomialKernelMarginal w q = polynomialKernelMarginal w r :=
  Subtype.val_injective (congrArg (groupCircleCalculus w) h)

theorem polynomialLaurentSynthesis_conjugate {ι : Type*} [DecidableEq (FreeGroup ι)]
    (v : ι → FreeGroup ι →₀ ℝ) (w : FreeGroup ι) (hw : orderOf w = 0)
    (d : (ℤ × ℤ) →₀ ℂ) (q : torusCharacterAlgebra)
    (hr : ∀ z, ((bundledCharacterSynthesis d).val z).im = 0)
    (ha : ∀ z, (bundledCharacterSynthesis d).val z.swap = -(bundledCharacterSynthesis d).val z)
    (he : weightedCharacterMarginal
      (cyclicCoefficientRestriction w hw (finiteSupportFreeCocycle v w))
        (bundledCharacterSynthesis d) = characterMarginal q.val) :
    IsCoarseConjugateVariable _ (polynomialCoreTrace (FreeGroup ι))
      (coarseDerivationRightMul _ (finiteCocycleCoreDerivation v)
        (polynomialTensorSynthesis w (laurentKernelCoefficients d)))
      (polynomialKernelMarginal w q) := by
  have hm := polynomialKernelMarginal_congr w
    (weightedCharacterKernel (cyclicCoefficientRestriction w hw (finiteSupportFreeCocycle v w))
      (bundledCharacterSynthesis d)) q he
  exact hm ▸ finiteCocycle_weighted_conjugate v w hw (bundledCharacterSynthesis d) hr ha
    (polynomialTensorSynthesis w (laurentKernelCoefficients d))
    (polynomialLaurentSynthesis_map w hw d)

theorem polynomialLaurentSynthesis_coboundary_real {ι : Type*} [DecidableEq (FreeGroup ι)]
    (i : ι) (x : FreeGroup ι →₀ ℝ) (w : FreeGroup ι) (hw : orderOf w = 0)
    (d : (ℤ × ℤ) →₀ ℂ)
    (hr : ∀ z, ((bundledCharacterSynthesis d).val z).im = 0)
    (ha : ∀ z, (bundledCharacterSynthesis d).val z.swap = -(bundledCharacterSynthesis d).val z) :
    coarseDerivationIsReal _ (finiteCoboundaryKernelDerivation i x
      (polynomialTensorSynthesis w (laurentKernelCoefficients d))) :=
  finiteCoboundaryKernelDerivation_real i x _ (polynomialLaurentSynthesis_skew w hw d hr ha)

theorem exists_corrected_coefficient_conjugate {ι : Type*} [DecidableEq (FreeGroup ι)]
    (v : ι → FreeGroup ι →₀ ℝ) (w : FreeGroup ι) (hw : orderOf w = 0)
    (θ : ℝ) (hθ : θ < 1/4)
    (h0 : |cyclicCoefficientRestriction w hw (finiteSupportFreeCocycle v w) 0 - 1| ≤ θ)
    (hs : ∀ n : ℤ, n ≠ 0 → |cyclicCoefficientRestriction w hw
      (finiteSupportFreeCocycle v w) n| ≤ θ)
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
  (exists_corrected_torus_coefficient_bounds
    (cyclicCoefficientRestriction w hw (finiteSupportFreeCocycle v w)) θ hθ h0 hs q hr ha c hc).elim
      (fun d hd => hd.elim (fun _ hk =>
        ⟨d, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1,
          polynomialLaurentSynthesis_conjugate v w hw d q hk.1 hk.2.1 hk.2.2.1⟩))

end CStarAbsorption
