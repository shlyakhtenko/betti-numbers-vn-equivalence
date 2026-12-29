import CStarAbsorption.CoboundaryGenerator
import CStarAbsorption.CoarseInnerDerivation

/-! # Equality of coarse derivations on a unitary-generated algebra -/
namespace CStarAbsorption

open scoped TensorProduct

set_option synthInstance.maxHeartbeats 80000

variable {A : Type*} [Ring A] [Algebra ℂ A]

noncomputable def coarseDerivationEqualizer (D E : CoarseDerivation A) : Subalgebra ℂ A where
  carrier := {a | D.toLinearMap a = E.toLinearMap a}
  zero_mem' := by simp
  one_mem' := by simp only [Set.mem_setOf_eq, coarseDerivation_one]
  add_mem' := by
    intro a b ha hb
    change D.toLinearMap (a+b) = E.toLinearMap (a+b)
    rw [map_add, map_add, ha, hb]
  mul_mem' := by
    intro a b ha hb
    change D.toLinearMap (a*b) = E.toLinearMap (a*b)
    rw [D.leibniz', E.leibniz', ha, hb]
  algebraMap_mem' := by intro c; simp only [Set.mem_setOf_eq, coarseDerivation_algebraMap]

theorem coarseLeft_injective_of_left_inverse (a b : A) (hba : b*a = 1) :
    Function.Injective (coarseLeft A a) := by
  intro U V h
  have ht := congrArg (coarseLeft A b) h
  simpa only [coarseLeft_mul, hba, coarseLeft_one] using ht

theorem coarseDerivation_agree_inverse (D E : CoarseDerivation A) (a b : A)
    (hab : a*b = 1) (hba : b*a = 1) (ha : D.toLinearMap a = E.toLinearMap a) :
    D.toLinearMap b = E.toLinearMap b := by
  apply coarseLeft_injective_of_left_inverse a b hba
  apply add_right_cancel (b := coarseRight A (D.toLinearMap a) b)
  rw [← D.leibniz', ha, ← E.leibniz', hab, coarseDerivation_one, coarseDerivation_one]

variable [StarRing A] [StarModule ℂ A]

theorem coarseDerivation_agree_unitary_adjoin (D E : CoarseDerivation A) (u : A)
    (hu : u * star u = 1) (hu' : star u * u = 1)
    (h : D.toLinearMap u = E.toLinearMap u) (a : A)
    (ha : a ∈ StarAlgebra.adjoin ℂ ({u} : Set A)) : D.toLinearMap a = E.toLinearMap a := by
  have hle : (StarAlgebra.adjoin ℂ ({u} : Set A)).toSubalgebra ≤
      coarseDerivationEqualizer D E := by
    rw [StarAlgebra.adjoin_toSubalgebra]
    apply Algebra.adjoin_le
    intro z hz
    simp only [Set.star_singleton, Set.mem_union, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact h
    · exact coarseDerivation_agree_inverse D E u (star u) hu hu' h
  exact hle ha

omit [StarRing A] [StarModule ℂ A] in
theorem coarseInnerDerivation_neg_apply (Q : CoarseTensor A) (a : A) :
    (coarseInnerDerivation A (-Q)).toLinearMap a =
      coarseRight A Q a - coarseLeft A a Q := by
  have hl : coarseLeft A a (-Q) = -coarseLeft A a Q :=
    mul_neg (a ⊗ₜ[ℂ] (1 : Aᵐᵒᵖ)) Q
  have hr : coarseRight A (-Q) a = -coarseRight A Q a :=
    mul_neg ((1 : A) ⊗ₜ[ℂ] MulOpposite.op a) Q
  exact (congrArg₂ (fun U V : CoarseTensor A => U-V) hl hr).trans (neg_sub_neg _ _)

set_option maxHeartbeats 800000 in
theorem polynomialRegular_unitary {G : Type*} [Group G] (g : G) :
    polynomialRegular g * star (polynomialRegular g) = 1 ∧
      star (polynomialRegular g) * polynomialRegular g = 1 := by
  constructor
  · exact (congrArg (fun a => polynomialRegular g * a) (polynomialRegular_star g)).trans
      ((polynomialRegular_mul g g⁻¹).symm.trans
        ((congrArg (polynomialRegular (G := G)) (mul_inv_cancel g)).trans
          (polynomialRegular_one G)))
  · exact (congrArg (fun a => a * polynomialRegular g) (polynomialRegular_star g)).trans
      ((polynomialRegular_mul g⁻¹ g).symm.trans
        ((congrArg (polynomialRegular (G := G)) (inv_mul_cancel g)).trans
          (polynomialRegular_one G)))

set_option maxHeartbeats 800000 in
theorem finiteCoboundaryKernelDerivation_cyclic {ι : Type*} (i : ι)
    (x : FreeGroup ι →₀ ℝ) (K : CoarseTensor (reducedPolynomialCore (FreeGroup ι)))
    (a : reducedPolynomialCore (FreeGroup ι))
    (ha : a ∈ StarAlgebra.adjoin ℂ ({polynomialRegular (FreeGroup.of i)} : Set _)) :
    (finiteCoboundaryKernelDerivation i x K).toLinearMap a =
      coarseRight _ (finiteDiagonalTensor (FreeGroup ι) x * K) a -
      coarseLeft _ a (finiteDiagonalTensor (FreeGroup ι) x * K) := by
  let Q : CoarseTensor (reducedPolynomialCore (FreeGroup ι)) :=
    finiteDiagonalTensor (FreeGroup ι) x * K
  have hgen : (finiteCoboundaryKernelDerivation i x K).toLinearMap
      (polynomialRegular (FreeGroup.of i)) =
      (coarseInnerDerivation _ (-Q)).toLinearMap (polynomialRegular (FreeGroup.of i)) :=
    (finiteCoboundaryKernelDerivation_moving i x K).trans
      (coarseInnerDerivation_neg_apply Q (polynomialRegular (FreeGroup.of i))).symm
  exact (coarseDerivation_agree_unitary_adjoin
    (finiteCoboundaryKernelDerivation i x K) (coarseInnerDerivation _ (-Q))
    (polynomialRegular (FreeGroup.of i)) (polynomialRegular_unitary (FreeGroup.of i)).1
    (polynomialRegular_unitary (FreeGroup.of i)).2 hgen a ha).trans
      (coarseInnerDerivation_neg_apply Q a)

end CStarAbsorption
