import CStarAbsorption.LaurentMultiplierTrace

/-! # Complex-linear character evaluation in the algebraic polynomial core -/
namespace CStarAbsorption

open MulOpposite
open scoped TensorProduct

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

noncomputable def polynomialCharacterTensorValue {G : Type*} [Group G] [DecidableEq G]
    (w : G) (hw : orderOf w = 0) (q : torusCharacterAlgebra) :
    CoarseTensor (reducedPolynomialCore G) :=
  Classical.choose (characterTensorEvaluation_polynomial_lift w hw q)

theorem polynomialCharacterTensorValue_map {G : Type*} [Group G] [DecidableEq G]
    (w : G) (hw : orderOf w = 0) (q : torusCharacterAlgebra) :
    coarseTensorMap (reducedPolynomialCore G).subtype.toLinearMap
      (polynomialCharacterTensorValue w hw q) = characterTensorEvaluation w q :=
  Classical.choose_spec (characterTensorEvaluation_polynomial_lift w hw q)

noncomputable def polynomialCharacterTensor {G : Type*} [Group G] [DecidableEq G]
    (w : G) (hw : orderOf w = 0) : torusCharacterAlgebra →ₗ[ℂ]
      CoarseTensor (reducedPolynomialCore G) where
  toFun := polynomialCharacterTensorValue w hw
  map_add' p q := by
    apply coarseTensorMap_injective (reducedPolynomialCore G).subtype.toLinearMap
      Subtype.val_injective
    exact (polynomialCharacterTensorValue_map w hw (p+q)).trans
      ((map_add (characterTensorLinearMap w hw) p q).trans
        ((congrArg₂ (fun U V : CoarseTensor (reducedGroupAlgebra G) => U+V)
          (polynomialCharacterTensorValue_map w hw p).symm
          (polynomialCharacterTensorValue_map w hw q).symm).trans
          (map_add (coarseTensorMap (reducedPolynomialCore G).subtype.toLinearMap) _ _).symm))
  map_smul' a q := by
    apply coarseTensorMap_injective (reducedPolynomialCore G).subtype.toLinearMap
      Subtype.val_injective
    exact (polynomialCharacterTensorValue_map w hw (a • q)).trans
      ((map_smul (characterTensorLinearMap w hw) a q).trans
        ((congrArg (fun U : CoarseTensor (reducedGroupAlgebra G) => a • U)
          (polynomialCharacterTensorValue_map w hw q).symm).trans
          (map_smul (coarseTensorMap (reducedPolynomialCore G).subtype.toLinearMap) a _).symm))

theorem polynomialCharacterTensor_unique {G : Type*} [Group G] [DecidableEq G]
    (w : G) (hw : orderOf w = 0) (q : torusCharacterAlgebra)
    (K : CoarseTensor (reducedPolynomialCore G))
    (hK : coarseTensorMap (reducedPolynomialCore G).subtype.toLinearMap K =
      characterTensorEvaluation w q) : K = polynomialCharacterTensor w hw q :=
  coarseTensorMap_injective (reducedPolynomialCore G).subtype.toLinearMap
    Subtype.val_injective (hK.trans (polynomialCharacterTensorValue_map w hw q).symm)

noncomputable def ambientLaurentKernelLinear : torusCharacterAlgebra →ₗ[ℂ] torusCharacterAlgebra :=
  LinearMap.mulLeft ℂ (bundledTorusCharacter (1,-1) - 1)

noncomputable def cyclicMultiplierTrace {ι : Type*} [DecidableEq (FreeGroup ι)]
    (v : ι → FreeGroup ι →₀ ℝ) (w : FreeGroup ι) (hw : orderOf w = 0) (n : ℤ) :
    torusCharacterAlgebra →ₗ[ℂ] ℂ :=
  (coarseDerivationKernelTrace (polynomialCoreTrace (FreeGroup ι))
    (finiteCocycleCoreDerivation v) (polynomialRegular (w^n))).comp
      ((polynomialCharacterTensor w hw).comp ambientLaurentKernelLinear)

theorem cyclicMultiplierTrace_character {ι : Type*} [DecidableEq (FreeGroup ι)]
    (v : ι → FreeGroup ι →₀ ℝ) (w : FreeGroup ι) (hw : orderOf w = 0) (n j k : ℤ) :
    cyclicMultiplierTrace v w hw n (bundledTorusCharacter (j,k)) =
      ((finiteSupportFreeCocycle v w (w^k) : ℂ) -
        (finiteSupportFreeCocycle v w (w^(-j)) : ℂ)) * (if k+j+n = 0 then 1 else 0) :=
  finiteCocycle_lifted_character_multiplier_trace v w hw n j k _
    (polynomialCharacterTensorValue_map w hw (ambientLaurentKernel (bundledTorusCharacter (j,k))))

noncomputable def bundledCharacterSynthesis : ((ℤ × ℤ) →₀ ℂ) →ₗ[ℂ] torusCharacterAlgebra :=
  Finsupp.linearCombination ℂ bundledTorusCharacter

theorem bundledCharacterSynthesis_surjective : Function.Surjective bundledCharacterSynthesis := by
  intro q
  obtain ⟨c, hc⟩ := characterSynthesis_surjective_on_algebra q
  refine ⟨c, ?_⟩
  apply Subtype.ext
  change torusCharacterAlgebra.subtype.toLinearMap
    (∑ p ∈ c.support, c p • bundledTorusCharacter p) = q.val
  simp only [map_sum, map_smul]
  exact hc

theorem cyclicMultiplierTrace_synthesis {ι : Type*} [DecidableEq (FreeGroup ι)]
    (v : ι → FreeGroup ι →₀ ℝ) (w : FreeGroup ι) (hw : orderOf w = 0) (n : ℤ)
    (c : (ℤ × ℤ) →₀ ℂ) :
    cyclicMultiplierTrace v w hw n (bundledCharacterSynthesis c) =
      ∑ p ∈ c.support, c p *
        (((finiteSupportFreeCocycle v w (w^p.2) : ℂ) -
          (finiteSupportFreeCocycle v w (w^(-p.1)) : ℂ)) *
          (if p.2+p.1+n = 0 then 1 else 0)) := by
  change cyclicMultiplierTrace v w hw n (∑ p ∈ c.support, c p • bundledTorusCharacter p) = _
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro p hp
  exact congrArg (fun z : ℂ => c p * z) (cyclicMultiplierTrace_character v w hw n p.1 p.2)

theorem cyclicMultiplierTrace_eq_lift {ι : Type*} [DecidableEq (FreeGroup ι)]
    (v : ι → FreeGroup ι →₀ ℝ) (w : FreeGroup ι) (hw : orderOf w = 0) (n : ℤ)
    (q : torusCharacterAlgebra) (K : CoarseTensor (reducedPolynomialCore (FreeGroup ι)))
    (hK : coarseTensorMap (reducedPolynomialCore (FreeGroup ι)).subtype.toLinearMap K =
      characterTensorEvaluation w (ambientLaurentKernel q)) :
    cyclicMultiplierTrace v w hw n q =
      coarseTrace _ (polynomialCoreTrace (FreeGroup ι))
        ((coarseDerivationRightMul _ (finiteCocycleCoreDerivation v) K).toLinearMap
          (polynomialRegular (w^n))) :=
  congrArg (coarseDerivationKernelTrace (polynomialCoreTrace (FreeGroup ι))
    (finiteCocycleCoreDerivation v) (polynomialRegular (w^n)))
      (polynomialCharacterTensor_unique w hw (ambientLaurentKernel q) K hK).symm

theorem cyclicMultiplierTrace_finite_formula {ι : Type*} [DecidableEq (FreeGroup ι)]
    (v : ι → FreeGroup ι →₀ ℝ) (w : FreeGroup ι) (hw : orderOf w = 0) (n : ℤ)
    (q : torusCharacterAlgebra) :
    ∃ c : (ℤ × ℤ) →₀ ℂ, bundledCharacterSynthesis c = q ∧
      cyclicMultiplierTrace v w hw n q =
        ∑ p ∈ c.support, c p *
          (((finiteSupportFreeCocycle v w (w^p.2) : ℂ) -
            (finiteSupportFreeCocycle v w (w^(-p.1)) : ℂ)) *
            (if p.2+p.1+n = 0 then 1 else 0)) := by
  let h := bundledCharacterSynthesis_surjective q
  let c := Classical.choose h
  have hc := Classical.choose_spec h
  exact ⟨c, hc, (congrArg (cyclicMultiplierTrace v w hw n) hc.symm).trans
    (cyclicMultiplierTrace_synthesis v w hw n c)⟩

end CStarAbsorption
