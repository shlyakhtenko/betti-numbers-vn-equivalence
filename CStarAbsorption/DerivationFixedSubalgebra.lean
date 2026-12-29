import CStarAbsorption.DerivationCyclicRestriction

/-! # Fixed star subalgebras for finite coboundary derivations -/
namespace CStarAbsorption

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

variable {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]

theorem coarseDerivation_agree_adjoin (D E : CoarseDerivation A) (s : Set A)
    (h : ∀ u ∈ s, D.toLinearMap u = E.toLinearMap u)
    (hstar : ∀ u ∈ s, D.toLinearMap (star u) = E.toLinearMap (star u))
    (a : A) (ha : a ∈ StarAlgebra.adjoin ℂ s) :
    D.toLinearMap a = E.toLinearMap a := by
  have hle : (StarAlgebra.adjoin ℂ s).toSubalgebra ≤ coarseDerivationEqualizer D E := by
    rw [StarAlgebra.adjoin_toSubalgebra]
    exact Algebra.adjoin_le (fun z hz => hz.elim (h z)
      (fun hz => by simpa only [star_star] using hstar (star z) hz))
  exact hle ha

theorem coarseDerivation_agree_unitaries_adjoin (D E : CoarseDerivation A) (s : Set A)
    (hu : ∀ u ∈ s, u * star u = 1 ∧ star u * u = 1)
    (h : ∀ u ∈ s, D.toLinearMap u = E.toLinearMap u)
    (a : A) (ha : a ∈ StarAlgebra.adjoin ℂ s) :
    D.toLinearMap a = E.toLinearMap a :=
  coarseDerivation_agree_adjoin D E s h
    (fun u hu' => coarseDerivation_agree_inverse D E u (star u)
      (hu u hu').1 (hu u hu').2 (h u hu')) a ha

omit [StarRing A] [StarModule ℂ A] in
theorem coarseInnerDerivation_zero_apply (a : A) :
    (coarseInnerDerivation A 0).toLinearMap a = 0 := by
  simp only [coarseInnerDerivation_apply, coarseLeft, coarseRight, mul_zero, sub_self]

theorem coarseDerivation_zero_unitaries_adjoin (D : CoarseDerivation A) (s : Set A)
    (hu : ∀ u ∈ s, u * star u = 1 ∧ star u * u = 1)
    (h : ∀ u ∈ s, D.toLinearMap u = 0)
    (a : A) (ha : a ∈ StarAlgebra.adjoin ℂ s) : D.toLinearMap a = 0 :=
  (coarseDerivation_agree_unitaries_adjoin D (coarseInnerDerivation A 0) s hu
    (fun u hu' => (h u hu').trans (coarseInnerDerivation_zero_apply u).symm)
    a ha).trans (coarseInnerDerivation_zero_apply a)

attribute [local irreducible] reducedPolynomialCore

theorem finiteCoboundaryKernelDerivation_fixed_adjoin {ι : Type*} (i : ι)
    (x : FreeGroup ι →₀ ℝ) (K : CoarseTensor (reducedPolynomialCore (FreeGroup ι)))
    (a : reducedPolynomialCore (FreeGroup ι))
    (ha : a ∈ StarAlgebra.adjoin ℂ
      (Set.range (fun j : {j : ι // j ≠ i} => polynomialRegular (FreeGroup.of j.val)))) :
    (finiteCoboundaryKernelDerivation i x K).toLinearMap a = 0 :=
  coarseDerivation_zero_unitaries_adjoin (A := reducedPolynomialCore (FreeGroup ι))
    (finiteCoboundaryKernelDerivation i x K)
    (Set.range (fun j : {j : ι // j ≠ i} => polynomialRegular (FreeGroup.of j.val)))
    (Set.forall_mem_range.mpr (fun j : {j : ι // j ≠ i} => polynomialRegular_unitary (FreeGroup.of j.val)))
    (Set.forall_mem_range.mpr (fun j : {j : ι // j ≠ i} =>
      finiteCoboundaryKernelDerivation_fixed i j.val x K j.property)) a ha


end CStarAbsorption
