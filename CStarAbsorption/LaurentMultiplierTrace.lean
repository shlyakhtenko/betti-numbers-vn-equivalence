import CStarAbsorption.AmbientTraceCoefficient

/-! # Trace of the shifted Laurent multiplier -/
namespace CStarAbsorption

open MulOpposite
open scoped TensorProduct

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

noncomputable def coarseDerivationKernelTrace {A : Type*} [Ring A] [Algebra ℂ A]
    (τ : A →ₗ[ℂ] ℂ) (D : CoarseDerivation A) (a : A) : CoarseTensor A →ₗ[ℂ] ℂ :=
  (coarseTrace A τ).comp (LinearMap.mulLeft ℂ (D.toLinearMap a))

theorem coarseDerivationKernelTrace_apply {A : Type*} [Ring A] [Algebra ℂ A]
    (τ : A →ₗ[ℂ] ℂ) (D : CoarseDerivation A) (a : A) (K : CoarseTensor A) :
    coarseDerivationKernelTrace τ D a K =
      coarseTrace A τ ((coarseDerivationRightMul A D K).toLinearMap a) := rfl

noncomputable def polynomialLaurentMultiplier {G : Type*} [Group G] (w : G) (j k : ℤ) :
    CoarseTensor (reducedPolynomialCore G) :=
  polynomialRegular (w^(j+1)) ⊗ₜ[ℂ] op (polynomialRegular (w^(k-1))) -
    polynomialRegular (w^j) ⊗ₜ[ℂ] op (polynomialRegular (w^k))

theorem finiteCocycle_power_shift_difference {ι : Type*}
    (v : ι → FreeGroup ι →₀ ℝ) (w : FreeGroup ι) (n j : ℤ) :
    finiteSupportFreeCocycle v (w^n) (w^(-(j+1))) -
        finiteSupportFreeCocycle v (w^n) (w^(-j)) =
      finiteSupportFreeCocycle v w (w^(-(n+j))) - finiteSupportFreeCocycle v w (w^(-j)) := by
  have h₁ : w⁻¹*w^(-j) = w^(-(j+1)) := by
    rw [← zpow_neg_one, ← zpow_add]
    congr 1
    omega
  have h₂ : (w^n)⁻¹*w^(-j) = w^(-(n+j)) := by
    rw [← zpow_neg, ← zpow_add]
    congr 1
    omega
  simpa only [h₁, h₂] using finiteCocycle_power_coefficient_difference v w (w^(-j)) n

theorem finiteCocycle_multiplier_trace_difference {ι : Type*} [DecidableEq (FreeGroup ι)]
    (v : ι → FreeGroup ι →₀ ℝ) (w : FreeGroup ι) (hw : orderOf w = 0) (n j k : ℤ) :
    coarseDerivationKernelTrace (polynomialCoreTrace (FreeGroup ι)) (finiteCocycleCoreDerivation v)
      (polynomialRegular (w^n)) (polynomialLaurentMultiplier w j k) =
      ((finiteSupportFreeCocycle v (w^n) (w^(-(j+1))) : ℂ) -
        (finiteSupportFreeCocycle v (w^n) (w^(-j)) : ℂ)) *
        (if k+j+n = 0 then 1 else 0) := by
  let L := coarseDerivationKernelTrace (polynomialCoreTrace (FreeGroup ι))
    (finiteCocycleCoreDerivation v) (polynomialRegular (w^n))
  have h₁ := finiteCocycle_cyclic_tensor_trace v w hw n (j+1) (k-1)
  have hi : k-1+(j+1)+n = k+j+n := by omega
  simp only [hi] at h₁
  have h₂ := finiteCocycle_cyclic_tensor_trace v w hw n j k
  exact (map_sub L _ _).trans
    ((congrArg₂ (fun a b : ℂ => a-b) h₁ h₂).trans (sub_mul _ _ _).symm)

theorem finiteCocycle_multiplier_trace {ι : Type*} [DecidableEq (FreeGroup ι)]
    (v : ι → FreeGroup ι →₀ ℝ) (w : FreeGroup ι) (hw : orderOf w = 0) (n j k : ℤ) :
    coarseDerivationKernelTrace (polynomialCoreTrace (FreeGroup ι)) (finiteCocycleCoreDerivation v)
      (polynomialRegular (w^n)) (polynomialLaurentMultiplier w j k) =
      ((finiteSupportFreeCocycle v w (w^k) : ℂ) -
        (finiteSupportFreeCocycle v w (w^(-j)) : ℂ)) * (if k+j+n = 0 then 1 else 0) := by
  refine (finiteCocycle_multiplier_trace_difference v w hw n j k).trans ?_
  by_cases hi : k+j+n = 0
  · have he : -(n+j) = k := by omega
    have hc := finiteCocycle_power_shift_difference v w n j
    rw [he] at hc
    simp only [if_pos hi, mul_one, ← Complex.ofReal_sub]
    exact congrArg (fun a : ℝ => (a : ℂ)) hc
  · simp only [if_neg hi, mul_zero]

theorem ambientLaurentKernel_character (j k : ℤ) :
    ambientLaurentKernel (bundledTorusCharacter (j,k)) =
      bundledTorusCharacter (j+1,k-1) - bundledTorusCharacter (j,k) := by
  apply Subtype.ext
  change (torusCharacter (1,-1) - 1) * torusCharacter (j,k) =
    torusCharacter (j+1,k-1) - torusCharacter (j,k)
  rw [sub_mul, one_mul, ← torusCharacter_add]
  congr 2
  simp [sub_eq_add_neg, add_comm]

theorem polynomialLaurentMultiplier_map {G : Type*} [Group G] [DecidableEq G]
    (w : G) (hw : orderOf w = 0) (j k : ℤ) :
    coarseTensorMap (reducedPolynomialCore G).subtype.toLinearMap (polynomialLaurentMultiplier w j k) =
      characterTensorEvaluation w (ambientLaurentKernel (bundledTorusCharacter (j,k))) := by
  refine (map_sub (coarseTensorMap (reducedPolynomialCore G).subtype.toLinearMap) _ _).trans ?_
  refine (congrArg₂ (fun U V : CoarseTensor (reducedGroupAlgebra G) => U-V)
    (coarseTensorMap_tmul (reducedPolynomialCore G).subtype.toLinearMap
      (polynomialRegular (w^(j+1))) (polynomialRegular (w^(k-1))))
    (coarseTensorMap_tmul (reducedPolynomialCore G).subtype.toLinearMap
      (polynomialRegular (w^j)) (polynomialRegular (w^k)))).trans ?_
  exact ((congrArg (characterTensorEvaluation w) (ambientLaurentKernel_character j k)).trans
    ((map_sub (characterTensorLinearMap w hw) _ _).trans
      (congrArg₂ (fun U V : CoarseTensor (reducedGroupAlgebra G) => U-V)
        (characterTensorEvaluation_character w hw (j+1,k-1))
        (characterTensorEvaluation_character w hw (j,k))))).symm

theorem finiteCocycle_lifted_character_multiplier_trace {ι : Type*}
    [DecidableEq (FreeGroup ι)] (v : ι → FreeGroup ι →₀ ℝ)
    (w : FreeGroup ι) (hw : orderOf w = 0) (n j k : ℤ)
    (K : CoarseTensor (reducedPolynomialCore (FreeGroup ι)))
    (hK : coarseTensorMap (reducedPolynomialCore (FreeGroup ι)).subtype.toLinearMap K =
      characterTensorEvaluation w (ambientLaurentKernel (bundledTorusCharacter (j,k)))) :
    coarseTrace _ (polynomialCoreTrace (FreeGroup ι))
      ((coarseDerivationRightMul _ (finiteCocycleCoreDerivation v) K).toLinearMap
        (polynomialRegular (w^n))) =
      ((finiteSupportFreeCocycle v w (w^k) : ℂ) -
        (finiteSupportFreeCocycle v w (w^(-j)) : ℂ)) * (if k+j+n = 0 then 1 else 0) := by
  have he : K = polynomialLaurentMultiplier w j k :=
    coarseTensorMap_injective (reducedPolynomialCore (FreeGroup ι)).subtype.toLinearMap
      Subtype.val_injective (hK.trans (polynomialLaurentMultiplier_map w hw j k).symm)
  exact (congrArg (coarseDerivationKernelTrace (polynomialCoreTrace (FreeGroup ι))
    (finiteCocycleCoreDerivation v) (polynomialRegular (w^n))) he).trans
    (finiteCocycle_multiplier_trace v w hw n j k)

end CStarAbsorption
