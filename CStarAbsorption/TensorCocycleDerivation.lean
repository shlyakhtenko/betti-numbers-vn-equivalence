import CStarAbsorption.DiagonalPolynomialTensor

/-! # The group-basis derivation associated to a diagonal tensor cocycle -/
namespace CStarAbsorption

open MulOpposite
open scoped TensorProduct

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

variable {A G : Type*} [Ring A] [Algebra ℂ A] [Group G]

theorem coarseRight_product (U : CoarseTensor A) (a b : A) :
    coarseRight A U (a*b) = coarseRight A (coarseRight A U a) b := by
  simp [coarseRight, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, op_mul]

theorem coarseRight_diagonal_product (ρ : G →* A) (g h : G) (U : CoarseTensor A) :
    coarseRight A ((ρ g ⊗ₜ[ℂ] op (ρ g⁻¹)) * U) (ρ (g*h)) =
      coarseLeft A (ρ g) (coarseRight A U (ρ h)) := by
  simp only [coarseRight, coarseLeft, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, mul_one, ← op_mul, ← map_mul, inv_mul_cancel]

theorem diagonalCocycle_leibniz (ρ : G →* A) (C : G → CoarseTensor A)
    (hc : ∀ g h, C (g*h) = C g + (ρ g ⊗ₜ[ℂ] op (ρ g⁻¹)) * C h)
    (g h : G) :
    coarseRight A (C (g*h)) (ρ (g*h)) =
      coarseLeft A (ρ g) (coarseRight A (C h) (ρ h)) +
      coarseRight A (coarseRight A (C g) (ρ g)) (ρ h) := by
  rw [hc]
  have hadd (U V : CoarseTensor A) (a : A) :
      coarseRight A (U+V) a = coarseRight A U a + coarseRight A V a := mul_add _ _ _
  rw [hadd, coarseRight_diagonal_product, map_mul, coarseRight_product]
  exact add_comm _ _

noncomputable def polynomialRegularMonoidHom (G : Type*) [Group G] :
    G →* reducedPolynomialCore G where
  toFun := polynomialRegular
  map_one' := polynomialRegular_one G
  map_mul' := polynomialRegular_mul

noncomputable def finiteCocycleGroupDerivative {ι : Type*}
    (v : ι → FreeGroup ι →₀ ℝ) (g : FreeGroup ι) :
    CoarseTensor (reducedPolynomialCore (FreeGroup ι)) :=
  coarseRight _ (finiteDiagonalTensor (FreeGroup ι) (finiteSupportFreeCocycle v g)) (polynomialRegular g)

set_option maxHeartbeats 800000 in
theorem finiteCocycleGroupDerivative_leibniz {ι : Type*}
    (v : ι → FreeGroup ι →₀ ℝ) (g h : FreeGroup ι) :
    finiteCocycleGroupDerivative v (g*h) =
      coarseLeft _ (polynomialRegular g) (finiteCocycleGroupDerivative v h) +
      coarseRight _ (finiteCocycleGroupDerivative v g) (polynomialRegular h) := by
  apply diagonalCocycle_leibniz (polynomialRegularMonoidHom (FreeGroup ι))
    (fun g => finiteDiagonalTensor (FreeGroup ι) (finiteSupportFreeCocycle v g))
  intro a b
  have hd : diagonalPolynomialTensor (FreeGroup ι) a =
      polynomialRegular a ⊗ₜ[ℂ] op (polynomialRegular a⁻¹) := by
    unfold diagonalPolynomialTensor
    rfl
  exact (finiteDiagonalTensor_cocycle v a b).trans
    (congrArg (fun U => finiteDiagonalTensor (FreeGroup ι) (finiteSupportFreeCocycle v a) +
      U * finiteDiagonalTensor (FreeGroup ι) (finiteSupportFreeCocycle v b)) hd)

theorem finiteCocycleGroupDerivative_generator {ι : Type*}
    (v : ι → FreeGroup ι →₀ ℝ) (i : ι) :
    finiteCocycleGroupDerivative v (FreeGroup.of i) =
      coarseRight _ (finiteDiagonalTensor (FreeGroup ι) (v i)) (polynomialRegular (FreeGroup.of i)) :=
  congrArg (fun x => coarseRight _ (finiteDiagonalTensor (FreeGroup ι) x)
    (polynomialRegular (FreeGroup.of i))) (finiteSupportFreeCocycle_of v i)

theorem finiteCocycleGroupDerivative_fixed_generator {ι : Type*}
    (v : ι → FreeGroup ι →₀ ℝ) (i : ι) (hi : v i = 0) :
    finiteCocycleGroupDerivative v (FreeGroup.of i) = 0 := by
  have he := (finiteCocycleGroupDerivative_generator v i).trans
    (congrArg (fun x => coarseRight _ (finiteDiagonalTensor (FreeGroup ι) x)
      (polynomialRegular (FreeGroup.of i))) hi)
  have hz := congrArg (fun U => coarseRight _ U (polynomialRegular (FreeGroup.of i)))
    (map_zero (finiteDiagonalTensor (FreeGroup ι)))
  exact he.trans (hz.trans (mul_zero _))

theorem finiteCocycleGroupDerivative_kernel_leibniz {ι : Type*}
    (v : ι → FreeGroup ι →₀ ℝ)
    (K : CoarseTensor (reducedPolynomialCore (FreeGroup ι))) (g h : FreeGroup ι) :
    finiteCocycleGroupDerivative v (g*h) * K =
      coarseLeft _ (polynomialRegular g) (finiteCocycleGroupDerivative v h * K) +
      coarseRight _ (finiteCocycleGroupDerivative v g * K) (polynomialRegular h) := by
  exact (congrArg (fun U => U*K) (finiteCocycleGroupDerivative_leibniz v g h)).trans
    ((add_mul _ _ K).trans (congrArg₂ (fun U V : CoarseTensor
      (reducedPolynomialCore (FreeGroup ι)) => U+V)
      (coarseLeft_right_mul _ (polynomialRegular g) (finiteCocycleGroupDerivative v h) K).symm
      (coarseRight_right_mul _ (polynomialRegular h) (finiteCocycleGroupDerivative v g) K).symm))

end CStarAbsorption
