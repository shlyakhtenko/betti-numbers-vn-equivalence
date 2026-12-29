import CStarAbsorption.LaurentCoreKernel

/-! # Quantitative correction of an inner kernel -/
namespace CStarAbsorption
open scoped TensorProduct
open Complementation
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

theorem coarseInnerDerivation_sub_kernel {A : Type*} [Ring A] [Algebra ℂ A]
    (Q R : CoarseTensor A) (a : A) :
    (coarseInnerDerivation A Q).toLinearMap a - (coarseInnerDerivation A R).toLinearMap a =
      (coarseInnerDerivation A (Q-R)).toLinearMap a := by
  simp only [coarseInnerDerivation_apply, coarseLeft, coarseRight, mul_sub]
  abel

theorem rowColumnSize_inner_bound {G : Type*} [Group G]
    (Q : CoarseTensor (reducedGroupAlgebra G)) (a : reducedGroupAlgebra G) :
    rowColumnSize G ((coarseInnerDerivation _ Q).toLinearMap a) ≤
      2 * ‖a‖ * rowColumnSize G Q := by
  apply (rowColumnSize_sub_le _ _).trans
  convert add_le_add (rowColumnSize_outer_left a Q) (rowColumnSize_outer_right a Q) using 1; ring

theorem polynomialTensorSynthesis_mass_bound {G : Type*} [Group G] [DecidableEq G]
    (w : G) (c : (ℤ × ℤ) →₀ ℂ) :
    rowColumnSize G (coarseTensorMap (reducedPolynomialCore G).subtype.toLinearMap
      (polynomialTensorSynthesis w c)) ≤ 2 * torusCoefficientMass c := by
  have h := finiteDiagonalTensor_kernel_rowColumn_bound (Finsupp.single (1 : G) 1) w c
  simpa only [finiteDiagonalTensor_identity, one_mul, realFiniteVector_single,
    one_smul, groupDelta_norm, mul_one] using h

attribute [local irreducible] reducedPolynomialCore

theorem representedCore_inner_bound {G : Type*} [Group G]
    (Q : CoarseTensor (reducedPolynomialCore G)) (a : reducedPolynomialCore G) :
    rowColumnSize G (representedCoreDerivative (coarseInnerDerivation _ Q) a) ≤
      2 * ‖a.val‖ * rowColumnSize G
        (coarseTensorMap (reducedPolynomialCore G).subtype.toLinearMap Q) :=
  (le_of_eq (congrArg (rowColumnSize G)
    (coarseTensorMap_innerDerivation (reducedPolynomialCore G).subtype.toAlgHom Q a))).trans
      (rowColumnSize_inner_bound _ a.val)

theorem representedCore_inner_synthesis_bound {G : Type*} [Group G] [DecidableEq G]
    (w : G) (c : (ℤ × ℤ) →₀ ℂ) (a : reducedPolynomialCore G) :
    rowColumnSize G (representedCoreDerivative
      (coarseInnerDerivation _ (polynomialTensorSynthesis w c)) a) ≤
        4 * ‖a.val‖ * torusCoefficientMass c := by
  apply (representedCore_inner_bound (polynomialTensorSynthesis w c) a).trans
  convert mul_le_mul_of_nonneg_left (polynomialTensorSynthesis_mass_bound w c)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg a.val)) using 1; ring

theorem coarseInnerDerivation_mapped_sub {A M : Type*} [Ring A] [Algebra ℂ A]
    [AddCommGroup M] [Module ℂ M] (L : CoarseTensor A →ₗ[ℂ] M)
    (Q R : CoarseTensor A) (a : A) :
    L ((coarseInnerDerivation A Q).toLinearMap a) -
      L ((coarseInnerDerivation A R).toLinearMap a) =
        L ((coarseInnerDerivation A (Q-R)).toLinearMap a) :=
  (map_sub L _ _).symm.trans (congrArg L (coarseInnerDerivation_sub_kernel Q R a))

theorem representedCore_inner_synthesis_sub {G : Type*} [Group G]
    (w : G) (d c : (ℤ × ℤ) →₀ ℂ) (a : reducedPolynomialCore G) :
    representedCoreDerivative (coarseInnerDerivation _ (polynomialTensorSynthesis w d)) a -
      representedCoreDerivative (coarseInnerDerivation _ (polynomialTensorSynthesis w c)) a =
        representedCoreDerivative (coarseInnerDerivation _ (polynomialTensorSynthesis w (d-c))) a :=
  (coarseInnerDerivation_mapped_sub
    (coarseTensorMap (reducedPolynomialCore G).subtype.toLinearMap)
    (polynomialTensorSynthesis w d) (polynomialTensorSynthesis w c) a).trans
      (congrArg (fun Q : CoarseTensor (reducedPolynomialCore G) =>
        representedCoreDerivative (coarseInnerDerivation _ Q) a)
        (map_sub (polynomialTensorSynthesis w) d c).symm)

theorem inner_correction_numerical (N P m θ A : ℝ) (hP : 0 ≤ P) (hm0 : 0 ≤ m)
    (hNP : N ≤ P) (hm : m ≤ 4*θ*A) : 4*N*m ≤ 16*A*θ*P := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hNP) hm0,
    mul_nonneg hP (sub_nonneg.mpr hm)]

theorem inner_kernel_correction_marginal_bound {G : Type*} [Group G] [DecidableEq G]
    (w : G) (d c : (ℤ × ℤ) →₀ ℂ) (q : torusCharacterAlgebra)
    (θ A : ℝ) (hc : torusCoefficientMass (d-c) ≤ 4*θ*A) :
    rowColumnSize G
      (representedCoreDerivative (coarseInnerDerivation _ (polynomialTensorSynthesis w d))
        (polynomialKernelMarginal w q) -
       representedCoreDerivative (coarseInnerDerivation _ (polynomialTensorSynthesis w c))
        (polynomialKernelMarginal w q)) ≤ 16*A*θ*‖characterMarginal q.val‖ :=
  (le_of_eq (congrArg (rowColumnSize G)
    (representedCore_inner_synthesis_sub w d c (polynomialKernelMarginal w q)))).trans
      ((representedCore_inner_synthesis_bound w (d-c) (polynomialKernelMarginal w q)).trans
        (inner_correction_numerical _ _ _ θ A (norm_nonneg _)
          (torusCoefficientMass_nonneg (d-c)) (groupCircleCalculus_norm_le w _) hc))

theorem rowColumnSize_telescoping {G : Type*} [Group G]
    (U V W T : CoarseTensor (reducedGroupAlgebra G)) :
    rowColumnSize G (U-T) ≤
      rowColumnSize G (U-V) + rowColumnSize G (V-W) + rowColumnSize G (W-T) := by
  have he : U-T = (U-V)+(V-W)+(W-T) := by abel
  exact (le_of_eq (congrArg (rowColumnSize G) he)).trans
    ((rowColumnSize_add_le G _ _).trans
      (add_le_add (rowColumnSize_add_le G _ _) le_rfl))

theorem representedCoreDerivative_sub {G : Type*} [Group G]
    (D E : CoarseDerivation (reducedPolynomialCore G)) (a : reducedPolynomialCore G) :
    representedCoreDerivative (coarseDerivationSub D E) a =
      representedCoreDerivative D a - representedCoreDerivative E a :=
  map_sub (coarseTensorMap (reducedPolynomialCore G).subtype.toLinearMap) _ _

theorem corrected_cocycle_residual_bound {ι : Type*} [DecidableEq (FreeGroup ι)]
    (v : ι → FreeGroup ι →₀ ℝ) (w : FreeGroup ι) (d c : (ℤ × ℤ) →₀ ℂ)
    (p : ℤ →₀ ℂ) (q : torusCharacterAlgebra)
    (hp : circleCharacterSynthesis p = characterMarginal q.val)
    (θ A ε : ℝ)
    (hθ : ‖realFiniteVector (FreeGroup ι)
      (finiteSupportFreeCocycle v w - Finsupp.single 1 1)‖ = θ)
    (hd : torusCoefficientMass d ≤ 2*A)
    (hdc : torusCoefficientMass (d-c) ≤ 4*θ*A)
    (hε : rowColumnSize (FreeGroup ι)
      (representedCoreDerivative (coarseInnerDerivation _ (polynomialTensorSynthesis w c))
        (polynomialKernelMarginal w q) - 1) ≤ ε) :
    rowColumnSize (FreeGroup ι)
      (representedCoreDerivative
        (coarseDerivationRightMul _ (finiteCocycleCoreDerivation v)
          (polynomialTensorSynthesis w (laurentKernelCoefficients d)))
        (polynomialKernelMarginal w q) - 1) ≤
      ε + (8*A*(∑ n ∈ p.support, ‖p n‖ * (n.natAbs : ℝ)) +
        16*A*‖characterMarginal q.val‖)*θ := by
  have hfirst := laurentCocycleComparison_marginal_bound v w d p q hp A hd
  simp only [laurentCocycleComparison, representedCoreDerivative_sub, hθ] at hfirst
  exact ((rowColumnSize_telescoping _ _ _ 1).trans
    (add_le_add (add_le_add hfirst (inner_kernel_correction_marginal_bound w d c q θ A hdc))
      hε)).trans_eq (by ring)

end CStarAbsorption
