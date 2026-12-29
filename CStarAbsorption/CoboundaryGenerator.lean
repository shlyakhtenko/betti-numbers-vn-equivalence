import CStarAbsorption.PolynomialCoreDerivation

/-! # Moving and fixed generator values for the ambient derivation -/
namespace CStarAbsorption

open MulOpposite
open scoped TensorProduct

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

variable {A G : Type*} [Ring A] [Algebra ℂ A] [Group G]

theorem coarseRight_diagonal_cancel (ρ : G →* A) (g : G) (U : CoarseTensor A) :
    coarseRight A ((ρ g ⊗ₜ[ℂ] op (ρ g⁻¹))*U) (ρ g) = coarseLeft A (ρ g) U := by
  simp only [coarseRight, coarseLeft, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, ← op_mul, ← map_mul, inv_mul_cancel, map_one, op_one]

theorem coarseRight_subtract (U V : CoarseTensor A) (a : A) :
    coarseRight A (U-V) a = coarseRight A U a - coarseRight A V a := mul_sub _ _ _

theorem finiteDiagonalTensor_coboundary {G : Type*} [Group G] (g : G) (x : G →₀ ℝ) :
    coarseRight _ (finiteDiagonalTensor G (x - finiteRegularAction G g x))
      (polynomialRegular g) =
    coarseRight _ (finiteDiagonalTensor G x) (polynomialRegular g) -
      coarseLeft _ (polynomialRegular g) (finiteDiagonalTensor G x) := by
  have ht : coarseRight _ (diagonalPolynomialTensor G g * finiteDiagonalTensor G x)
      (polynomialRegular g) = coarseLeft _ (polynomialRegular g) (finiteDiagonalTensor G x) := by
    unfold diagonalPolynomialTensor
    exact coarseRight_diagonal_cancel (polynomialRegularMonoidHom G) g _
  exact (congrArg (fun U => coarseRight _ U (polynomialRegular g))
    (map_sub (finiteDiagonalTensor G) x (finiteRegularAction G g x))).trans
    ((coarseRight_subtract _ _ _).trans
      (congrArg (fun U => coarseRight _ (finiteDiagonalTensor G x) (polynomialRegular g) - U)
        ((congrArg (fun U => coarseRight _ U (polynomialRegular g))
          (finiteDiagonalTensor_translate g x)).trans ht)))

theorem finiteCocycleCoreDerivation_coboundary_generator {ι : Type*}
    (v : ι → FreeGroup ι →₀ ℝ) (i : ι) (x : FreeGroup ι →₀ ℝ)
    (hi : v i = x - finiteRegularAction (FreeGroup ι) (FreeGroup.of i) x) :
    (finiteCocycleCoreDerivation v).toLinearMap (polynomialRegular (FreeGroup.of i)) =
      coarseRight _ (finiteDiagonalTensor (FreeGroup ι) x) (polynomialRegular (FreeGroup.of i)) -
        coarseLeft _ (polynomialRegular (FreeGroup.of i)) (finiteDiagonalTensor (FreeGroup ι) x) :=
  (finiteCocycleCoreDerivation_regular v (FreeGroup.of i)).trans
    ((finiteCocycleGroupDerivative_generator v i).trans
      ((congrArg (fun y => coarseRight _ (finiteDiagonalTensor (FreeGroup ι) y)
        (polynomialRegular (FreeGroup.of i))) hi).trans
        (finiteDiagonalTensor_coboundary (FreeGroup.of i) x)))

theorem finiteCocycleCoreDerivation_kernel_coboundary {ι : Type*}
    (v : ι → FreeGroup ι →₀ ℝ) (i : ι) (x : FreeGroup ι →₀ ℝ)
    (hi : v i = x - finiteRegularAction (FreeGroup ι) (FreeGroup.of i) x)
    (K : CoarseTensor (reducedPolynomialCore (FreeGroup ι))) :
    (coarseDerivationRightMul _ (finiteCocycleCoreDerivation v) K).toLinearMap
        (polynomialRegular (FreeGroup.of i)) =
      coarseRight _ (finiteDiagonalTensor (FreeGroup ι) x * K)
        (polynomialRegular (FreeGroup.of i)) -
      coarseLeft _ (polynomialRegular (FreeGroup.of i))
        (finiteDiagonalTensor (FreeGroup ι) x * K) := by
  exact (congrArg (fun U => U*K)
    (finiteCocycleCoreDerivation_coboundary_generator v i x hi)).trans
    ((sub_mul _ _ K).trans (congrArg₂ (fun U V : CoarseTensor
      (reducedPolynomialCore (FreeGroup ι)) => U-V)
      (coarseRight_right_mul _ (polynomialRegular (FreeGroup.of i))
        (finiteDiagonalTensor (FreeGroup ι) x) K).symm
      (coarseLeft_right_mul _ (polynomialRegular (FreeGroup.of i))
        (finiteDiagonalTensor (FreeGroup ι) x) K).symm))

theorem finiteCocycleCoreDerivation_kernel_fixed {ι : Type*}
    (v : ι → FreeGroup ι →₀ ℝ) (i : ι) (hi : v i = 0)
    (K : CoarseTensor (reducedPolynomialCore (FreeGroup ι))) :
    (coarseDerivationRightMul _ (finiteCocycleCoreDerivation v) K).toLinearMap
      (polynomialRegular (FreeGroup.of i)) = 0 :=
  (finiteCocycleCoreDerivation_kernel_regular v K (FreeGroup.of i)).trans
    ((congrArg (fun U => U*K) (finiteCocycleGroupDerivative_fixed_generator v i hi)).trans
      (zero_mul K))

noncomputable def finiteCoboundaryGeneratorData {ι : Type*} (i : ι)
    (x : FreeGroup ι →₀ ℝ) : ι → FreeGroup ι →₀ ℝ := by
  classical
  exact fun j => if j = i then
    x - finiteRegularAction (FreeGroup ι) (FreeGroup.of i) x else 0

noncomputable def finiteCoboundaryKernelDerivation {ι : Type*} (i : ι)
    (x : FreeGroup ι →₀ ℝ) (K : CoarseTensor (reducedPolynomialCore (FreeGroup ι))) :
    CoarseDerivation (reducedPolynomialCore (FreeGroup ι)) :=
  coarseDerivationRightMul _ (finiteCocycleCoreDerivation (finiteCoboundaryGeneratorData i x)) K

theorem finiteCoboundaryKernelDerivation_moving {ι : Type*} (i : ι)
    (x : FreeGroup ι →₀ ℝ) (K : CoarseTensor (reducedPolynomialCore (FreeGroup ι))) :
    (finiteCoboundaryKernelDerivation i x K).toLinearMap
        (polynomialRegular (FreeGroup.of i)) =
      coarseRight _ (finiteDiagonalTensor (FreeGroup ι) x * K)
        (polynomialRegular (FreeGroup.of i)) -
      coarseLeft _ (polynomialRegular (FreeGroup.of i))
        (finiteDiagonalTensor (FreeGroup ι) x * K) := by
  apply finiteCocycleCoreDerivation_kernel_coboundary
  simp [finiteCoboundaryGeneratorData]

theorem finiteCoboundaryKernelDerivation_fixed {ι : Type*} (i j : ι)
    (x : FreeGroup ι →₀ ℝ) (K : CoarseTensor (reducedPolynomialCore (FreeGroup ι)))
    (hji : j ≠ i) :
    (finiteCoboundaryKernelDerivation i x K).toLinearMap
      (polynomialRegular (FreeGroup.of j)) = 0 := by
  apply finiteCocycleCoreDerivation_kernel_fixed
  simp only [finiteCoboundaryGeneratorData, if_neg hji]

end CStarAbsorption
