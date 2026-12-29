import CStarAbsorption.CoarseTensor

/-! # Noncommutative derivations with values in the coarse bimodule -/
namespace CStarAbsorption

variable (A : Type*) [Ring A] [Algebra ℂ A]

/-- A complex-linear derivation for the outer coarse bimodule actions. -/
structure CoarseDerivation extends A →ₗ[ℂ] CoarseTensor A where
  leibniz' : ∀ a b, toLinearMap (a * b) =
    coarseLeft A a (toLinearMap b) + coarseRight A (toLinearMap a) b

theorem coarseDerivation_one (δ : CoarseDerivation A) : δ.toLinearMap 1 = 0 := by
  have h := δ.leibniz' 1 1
  simp only [one_mul, coarseLeft_one, coarseRight_one] at h
  exact add_eq_left.mp h.symm

theorem coarseDerivation_algebraMap (δ : CoarseDerivation A) (c : ℂ) :
    δ.toLinearMap (algebraMap ℂ A c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, coarseDerivation_one, smul_zero]

noncomputable def coarseDerivationRightMul (δ : CoarseDerivation A) (K : CoarseTensor A) :
    CoarseDerivation A where
  toLinearMap := (LinearMap.mulRight ℂ K).comp δ.toLinearMap
  leibniz' a b := by
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, δ.leibniz', add_mul,
      coarseLeft_right_mul, coarseRight_right_mul]

theorem coarseDerivationRightMul_apply (δ : CoarseDerivation A) (K : CoarseTensor A) (a : A) :
    (coarseDerivationRightMul A δ K).toLinearMap a = δ.toLinearMap a * K := rfl

variable [StarRing A] [StarModule ℂ A]

def coarseDerivationIsReal (δ : CoarseDerivation A) : Prop :=
  ∀ a, δ.toLinearMap (star a) = coarseDagger A (δ.toLinearMap a)

theorem coarseDerivationRightMul_real (δ : CoarseDerivation A)
    (hδ : coarseDerivationIsReal A δ) (K : CoarseTensor A) (hK : coarseDagger A K = K) :
    coarseDerivationIsReal A (coarseDerivationRightMul A δ K) := by
  intro a
  simp only [coarseDerivationRightMul_apply, hδ a, coarseDagger_mul, hK]

end CStarAbsorption
