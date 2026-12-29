import CStarAbsorption.DerivationPowerBounds

/-! # Exact generator error for the full-core inner comparison -/
namespace CStarAbsorption
open scoped TensorProduct
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

theorem finiteDiagonalTensor_identity {G : Type*} [Group G] :
    finiteDiagonalTensor G (Finsupp.single 1 1) = 1 := by
  exact (finiteDiagonalTensor_single (1 : G) 1).trans
    ((one_smul ℝ (diagonalPolynomialTensor G 1)).trans (map_one _))

theorem coarseRight_sub_tensor {A : Type*} [Ring A] [Algebra ℂ A]
    (U V : CoarseTensor A) (a : A) :
    coarseRight A (U-V) a = coarseRight A U a - coarseRight A V a := mul_sub _ _ _

theorem coarseRight_diagonal_kernel {A G : Type*} [Ring A] [Algebra ℂ A] [Group G]
    (ρ : G →* A) (w : G) (Q : CoarseTensor A) :
    coarseRight A ((ρ w ⊗ₜ[ℂ] MulOpposite.op (ρ w⁻¹)) * Q - Q) (ρ w) =
      (coarseInnerDerivation A Q).toLinearMap (ρ w) := by
  rw [coarseRight_sub_tensor, coarseInnerDerivation_apply]
  simpa only [mul_one, map_one, coarseRight_one] using
    congrArg (fun U : CoarseTensor A => U - coarseRight A Q (ρ w))
      (coarseRight_diagonal_product ρ w 1 Q)

theorem diagonal_kernel_inner_at_regular {G : Type*} [Group G]
    (w : G) (Q : CoarseTensor (reducedPolynomialCore G)) :
    coarseRight _ (diagonalPolynomialTensor G w * Q - Q) (polynomialRegular w) =
      (coarseInnerDerivation _ Q).toLinearMap (polynomialRegular w) := by
  simpa only [diagonalPolynomialTensor, polynomialRegularMonoidHom] using
    coarseRight_diagonal_kernel (polynomialRegularMonoidHom G) w Q

theorem coarseRight_kernel_error {A : Type*} [Ring A] [Algebra ℂ A]
    (U K : CoarseTensor A) (a : A) :
    coarseRight A U a * K - coarseRight A K a =
      coarseRight A ((U-1)*K) a := by
  rw [sub_mul, one_mul, coarseRight_sub_tensor, coarseRight_right_mul]

theorem finiteDiagonalTensor_sub_identity {G : Type*} [Group G] (x : G →₀ ℝ) :
    finiteDiagonalTensor G (x - Finsupp.single 1 1) = finiteDiagonalTensor G x - 1 :=
  (map_sub (finiteDiagonalTensor G) x (Finsupp.single 1 1)).trans
    (congrArg (fun U : CoarseTensor (reducedPolynomialCore G) => finiteDiagonalTensor G x - U)
      finiteDiagonalTensor_identity)

attribute [local irreducible] reducedPolynomialCore

theorem finiteCocycle_kernel_generator_error {ι : Type*}
    (v : ι → FreeGroup ι →₀ ℝ) (w : FreeGroup ι)
    (K : CoarseTensor (reducedPolynomialCore (FreeGroup ι))) :
    (coarseDerivationRightMul _ (finiteCocycleCoreDerivation v) K).toLinearMap
        (polynomialRegular w) - coarseRight _ K (polynomialRegular w) =
      coarseRight _ (finiteDiagonalTensor (FreeGroup ι)
        (finiteSupportFreeCocycle v w - Finsupp.single 1 1) * K) (polynomialRegular w) := by
  exact (congrArg (fun U : CoarseTensor (reducedPolynomialCore (FreeGroup ι)) =>
      U - coarseRight _ K (polynomialRegular w))
    (finiteCocycleCoreDerivation_kernel_regular v K w)).trans
      ((coarseRight_kernel_error (finiteDiagonalTensor (FreeGroup ι) (finiteSupportFreeCocycle v w))
        K (polynomialRegular w)).trans
        (congrArg (fun U : CoarseTensor (reducedPolynomialCore (FreeGroup ι)) =>
          coarseRight _ (U*K) (polynomialRegular w))
          (finiteDiagonalTensor_sub_identity (finiteSupportFreeCocycle v w)).symm))

theorem finiteCocycle_inner_generator_error {ι : Type*}
    (v : ι → FreeGroup ι →₀ ℝ) (w : FreeGroup ι)
    (Q K : CoarseTensor (reducedPolynomialCore (FreeGroup ι)))
    (hK : K = diagonalPolynomialTensor (FreeGroup ι) w * Q - Q) :
    (coarseDerivationSub (coarseDerivationRightMul _ (finiteCocycleCoreDerivation v) K)
      (coarseInnerDerivation _ Q)).toLinearMap (polynomialRegular w) =
      coarseRight _ (finiteDiagonalTensor (FreeGroup ι)
        (finiteSupportFreeCocycle v w - Finsupp.single 1 1) * K) (polynomialRegular w) := by
  exact (congrArg (fun U : CoarseTensor (reducedPolynomialCore (FreeGroup ι)) =>
      (coarseDerivationRightMul _ (finiteCocycleCoreDerivation v) K).toLinearMap
        (polynomialRegular w) - U)
    ((congrArg (fun T : CoarseTensor (reducedPolynomialCore (FreeGroup ι)) =>
      coarseRight _ T (polynomialRegular w)) hK).trans
        (diagonal_kernel_inner_at_regular w Q)).symm).trans
          (finiteCocycle_kernel_generator_error v w K)

theorem rowColumnSize_right_regular_le {G : Type*} [Group G]
    (U : CoarseTensor (reducedGroupAlgebra G)) (w : G) :
    rowColumnSize G (coarseRight _ U (regularElement w)) ≤ rowColumnSize G U :=
  (rowColumnSize_outer_right (regularElement w) U).trans
    ((mul_le_mul_of_nonneg_left (regularElement_norm_le_one w)
      (rowColumnSize_nonneg G U)).trans_eq (mul_one _))

theorem polynomialCore_right_regular_bound {G : Type*} [Group G]
    (U : CoarseTensor (reducedPolynomialCore G)) (w : G) :
    rowColumnSize G (coarseTensorMap (reducedPolynomialCore G).subtype.toLinearMap
      (coarseRight _ U (polynomialRegular w))) ≤
    rowColumnSize G (coarseTensorMap (reducedPolynomialCore G).subtype.toLinearMap U) :=
  (le_of_eq (congrArg (rowColumnSize G)
    (coarseTensorMap_right (reducedPolynomialCore G).subtype.toAlgHom
      (polynomialRegular w) U))).trans (rowColumnSize_right_regular_le _ w)

theorem finiteCocycle_inner_generator_bound {ι : Type*} [DecidableEq (FreeGroup ι)]
    (v : ι → FreeGroup ι →₀ ℝ) (w : FreeGroup ι)
    (Q : CoarseTensor (reducedPolynomialCore (FreeGroup ι))) (c : (ℤ × ℤ) →₀ ℂ)
    (hK : polynomialTensorSynthesis w c = diagonalPolynomialTensor (FreeGroup ι) w * Q - Q) :
    coreDerivativeSize
      (coarseDerivationSub
        (coarseDerivationRightMul _ (finiteCocycleCoreDerivation v) (polynomialTensorSynthesis w c))
        (coarseInnerDerivation _ Q)) w ≤
      2 * ‖realFiniteVector (FreeGroup ι)
        (finiteSupportFreeCocycle v w - Finsupp.single 1 1)‖ * torusCoefficientMass c :=
  (le_of_eq (congrArg (fun U : CoarseTensor (reducedPolynomialCore (FreeGroup ι)) =>
    rowColumnSize (FreeGroup ι)
      (coarseTensorMap (reducedPolynomialCore (FreeGroup ι)).subtype.toLinearMap U))
    (finiteCocycle_inner_generator_error v w Q (polynomialTensorSynthesis w c) hK))).trans
      ((polynomialCore_right_regular_bound _ w).trans
        (finiteDiagonalTensor_kernel_rowColumn_bound
          (finiteSupportFreeCocycle v w - Finsupp.single 1 1) w c))

theorem finiteCocycle_inner_laurent_bound {ι : Type*} [DecidableEq (FreeGroup ι)]
    (v : ι → FreeGroup ι →₀ ℝ) (w : FreeGroup ι)
    (Q : CoarseTensor (reducedPolynomialCore (FreeGroup ι)))
    (c : (ℤ × ℤ) →₀ ℂ) (p : ℤ →₀ ℂ)
    (hK : polynomialTensorSynthesis w c = diagonalPolynomialTensor (FreeGroup ι) w * Q - Q) :
    rowColumnSize (FreeGroup ι) (representedCoreDerivative
      (coarseDerivationSub
        (coarseDerivationRightMul _ (finiteCocycleCoreDerivation v) (polynomialTensorSynthesis w c))
        (coarseInnerDerivation _ Q))
      (∑ n ∈ p.support, p n • polynomialRegular (w^n))) ≤
      (∑ n ∈ p.support, ‖p n‖ * (n.natAbs : ℝ)) *
        (2 * ‖realFiniteVector (FreeGroup ι)
          (finiteSupportFreeCocycle v w - Finsupp.single 1 1)‖ * torusCoefficientMass c) :=
  (coreDerivativeSize_laurent_sum_le _ w p).trans
    (mul_le_mul_of_nonneg_left (finiteCocycle_inner_generator_bound v w Q c hK)
      (Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (Nat.cast_nonneg _))))

end CStarAbsorption
