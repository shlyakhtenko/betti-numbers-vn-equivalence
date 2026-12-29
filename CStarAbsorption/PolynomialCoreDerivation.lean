import CStarAbsorption.PolynomialCoreEquivalence
import CStarAbsorption.CoarseDerivation

/-! # Extension of group-basis Leibniz identities to the polynomial core -/
namespace CStarAbsorption

open MulOpposite
open scoped TensorProduct

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

variable {A : Type*} [Ring A] [Algebra ℂ A]

noncomputable def coarseLeibnizDefect (D : A →ₗ[ℂ] CoarseTensor A) :
    A →ₗ[ℂ] A →ₗ[ℂ] CoarseTensor A :=
  LinearMap.mk₂ ℂ (fun a b => D (a*b) -
    (coarseLeft A a (D b) + coarseRight A (D a) b))
    (by intro a b c; simp [add_mul, map_add, coarseLeft, coarseRight,
        TensorProduct.add_tmul, mul_add, add_mul]; abel)
    (by intro c a b; simp only [smul_mul_assoc, map_smul, coarseLeft, coarseRight,
        ← TensorProduct.smul_tmul', mul_smul_comm, smul_add, smul_sub])
    (by intro a b c; simp [mul_add, map_add, coarseLeft, coarseRight,
        TensorProduct.tmul_add, mul_add, add_mul]; abel)
    (by intro c a b; simp only [mul_smul_comm, map_smul, coarseLeft, coarseRight,
        op_smul, TensorProduct.tmul_smul, smul_mul_assoc, smul_add, smul_sub])

theorem polynomialCore_linearMap_ext {G M : Type*} [Group G]
    [AddCommGroup M] [Module ℂ M] (L R : reducedPolynomialCore G →ₗ[ℂ] M)
    (h : ∀ g, L (polynomialRegular g) = R (polynomialRegular g)) : L = R := by
  apply LinearMap.ext
  intro a
  obtain ⟨p, rfl⟩ := polynomialCoreMap_surjective G a
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add p q hp hq => simp only [map_add, hp, hq]
  | single g c =>
    exact (congrArg L (polynomialCoreMap_single g c)).trans
      ((map_smul L c (polynomialRegular g)).trans
        ((congrArg (fun m : M => c • m) (h g)).trans
          ((map_smul R c (polynomialRegular g)).symm.trans
            (congrArg R (polynomialCoreMap_single g c)).symm)))

theorem polynomialCore_leibniz_of_basis {G : Type*} [Group G]
    (D : reducedPolynomialCore G →ₗ[ℂ] CoarseTensor (reducedPolynomialCore G))
    (hD : ∀ g h, D (polynomialRegular g * polynomialRegular h) =
      coarseLeft _ (polynomialRegular g) (D (polynomialRegular h)) +
      coarseRight _ (D (polynomialRegular g)) (polynomialRegular h))
    (a b : reducedPolynomialCore G) :
    D (a*b) = coarseLeft _ a (D b) + coarseRight _ (D a) b := by
  have hz : coarseLeibnizDefect D = 0 := by
    refine polynomialCore_linearMap_ext (G := G)
      (M := reducedPolynomialCore G →ₗ[ℂ] CoarseTensor (reducedPolynomialCore G))
      (coarseLeibnizDefect D) 0 ?_
    intro g
    refine polynomialCore_linearMap_ext (G := G)
      (M := CoarseTensor (reducedPolynomialCore G))
      ((coarseLeibnizDefect D) (polynomialRegular g)) 0 ?_
    intro h
    change D (polynomialRegular g * polynomialRegular h) -
      (coarseLeft _ (polynomialRegular g) (D (polynomialRegular h)) +
        coarseRight _ (D (polynomialRegular g)) (polynomialRegular h)) = 0
    exact sub_eq_zero.mpr (hD g h)
  exact sub_eq_zero.mp (congrArg (fun L => L a b) hz)

noncomputable def polynomialCoreDerivationOfGroup {G : Type*} [Group G]
    (d : G → CoarseTensor (reducedPolynomialCore G))
    (hd : ∀ g h, d (g*h) = coarseLeft _ (polynomialRegular g) (d h) +
      coarseRight _ (d g) (polynomialRegular h)) :
    CoarseDerivation (reducedPolynomialCore G) where
  toLinearMap := polynomialCoreLinearExtension d
  leibniz' := polynomialCore_leibniz_of_basis (G := G) (polynomialCoreLinearExtension d) (by
    intro g h
    exact (congrArg (polynomialCoreLinearExtension d) (polynomialRegular_mul g h).symm).trans
      ((polynomialCoreLinearExtension_regular d (g*h)).trans ((hd g h).trans
        (congrArg₂ (fun U V : CoarseTensor (reducedPolynomialCore G) =>
          coarseLeft _ (polynomialRegular g) U + coarseRight _ V (polynomialRegular h))
          (polynomialCoreLinearExtension_regular d h).symm
          (polynomialCoreLinearExtension_regular d g).symm))))

theorem polynomialCoreDerivationOfGroup_regular {G : Type*} [Group G]
    (d : G → CoarseTensor (reducedPolynomialCore G))
    (hd : ∀ g h, d (g*h) = coarseLeft _ (polynomialRegular g) (d h) +
      coarseRight _ (d g) (polynomialRegular h)) (g : G) :
    (polynomialCoreDerivationOfGroup d hd).toLinearMap (polynomialRegular g) = d g :=
  polynomialCoreLinearExtension_regular d g

noncomputable def finiteCocycleCoreDerivation {ι : Type*} (v : ι → FreeGroup ι →₀ ℝ) :
    CoarseDerivation (reducedPolynomialCore (FreeGroup ι)) :=
  polynomialCoreDerivationOfGroup (finiteCocycleGroupDerivative v)
    (finiteCocycleGroupDerivative_leibniz v)

theorem finiteCocycleCoreDerivation_regular {ι : Type*}
    (v : ι → FreeGroup ι →₀ ℝ) (g : FreeGroup ι) :
    (finiteCocycleCoreDerivation v).toLinearMap (polynomialRegular g) =
      finiteCocycleGroupDerivative v g :=
  polynomialCoreDerivationOfGroup_regular _ _ g

theorem finiteCocycleCoreDerivation_kernel_regular {ι : Type*}
    (v : ι → FreeGroup ι →₀ ℝ)
    (K : CoarseTensor (reducedPolynomialCore (FreeGroup ι))) (g : FreeGroup ι) :
    (coarseDerivationRightMul _ (finiteCocycleCoreDerivation v) K).toLinearMap
      (polynomialRegular g) = finiteCocycleGroupDerivative v g * K :=
  congrArg (fun U => U*K) (finiteCocycleCoreDerivation_regular v g)

end CStarAbsorption
