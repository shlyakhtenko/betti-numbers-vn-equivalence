import CStarAbsorption.DerivationCyclicRestriction

/-! # Star-dagger conjugation and generator tests for reality -/
namespace CStarAbsorption

variable {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]

noncomputable def coarseDerivationConjugate (D : CoarseDerivation A) : CoarseDerivation A where
  toFun a := coarseDagger A (D.toLinearMap (star a))
  map_add' a b := by simp only [star_add, map_add]
  map_smul' c a := by
    simp only [star_smul, map_smul, map_smulₛₗ, RingHom.id_apply,
      starRingEnd_apply, star_star]
  leibniz' a b := by
    change coarseDagger A (D.toLinearMap (star (a*b))) =
      coarseLeft A a (coarseDagger A (D.toLinearMap (star b))) +
      coarseRight A (coarseDagger A (D.toLinearMap (star a))) b
    rw [star_mul, D.leibniz', map_add, coarseDagger_left, coarseDagger_right,
      star_star, star_star]
    exact add_comm _ _

theorem coarseDerivationConjugate_apply (D : CoarseDerivation A) (a : A) :
    (coarseDerivationConjugate D).toLinearMap a = coarseDagger A (D.toLinearMap (star a)) := rfl

theorem coarseDerivation_real_of_conjugate (D : CoarseDerivation A)
    (h : (coarseDerivationConjugate D).toLinearMap = D.toLinearMap) :
    coarseDerivationIsReal A D := by
  intro a
  have he := congrArg (fun L : A →ₗ[ℂ] CoarseTensor A => L a) h
  exact (coarseDagger_involutive A (D.toLinearMap (star a))).symm.trans
    (congrArg (coarseDagger A) he)

omit [StarRing A] [StarModule ℂ A] in
theorem coarseDerivation_agree_free_representation {ι : Type*}
    (D E : CoarseDerivation A) (ρ : FreeGroup ι →* A)
    (h : ∀ i, D.toLinearMap (ρ (FreeGroup.of i)) = E.toLinearMap (ρ (FreeGroup.of i)))
    (g : FreeGroup ι) : D.toLinearMap (ρ g) = E.toLinearMap (ρ g) := by
  induction g using FreeGroup.induction_on with
  | C1 => simp only [map_one, coarseDerivation_one]
  | of i => exact h i
  | inv_of i hi =>
    apply coarseDerivation_agree_inverse D E (ρ (FreeGroup.of i)) _ _ _ hi
    · simp only [← map_mul, mul_inv_cancel, map_one]
    · simp only [← map_mul, inv_mul_cancel, map_one]
  | mul g k hg hk => rw [map_mul, D.leibniz', E.leibniz', hg, hk]

set_option maxHeartbeats 800000 in
theorem freePolynomialCore_derivation_ext {ι : Type*}
    (D E : CoarseDerivation (reducedPolynomialCore (FreeGroup ι)))
    (h : ∀ i, D.toLinearMap (polynomialRegular (FreeGroup.of i)) =
      E.toLinearMap (polynomialRegular (FreeGroup.of i))) : D.toLinearMap = E.toLinearMap :=
  polynomialCore_linearMap_ext (G := FreeGroup ι)
    (M := CoarseTensor (reducedPolynomialCore (FreeGroup ι))) D.toLinearMap E.toLinearMap
    (coarseDerivation_agree_free_representation D E (polynomialRegularMonoidHom (FreeGroup ι)) h)

set_option maxHeartbeats 800000 in
theorem freePolynomialCore_real_of_generators {ι : Type*}
    (D : CoarseDerivation (reducedPolynomialCore (FreeGroup ι)))
    (h : ∀ i, D.toLinearMap (star (polynomialRegular (FreeGroup.of i))) =
      coarseDagger _ (D.toLinearMap (polynomialRegular (FreeGroup.of i)))) :
    coarseDerivationIsReal _ D := by
  apply coarseDerivation_real_of_conjugate
  apply freePolynomialCore_derivation_ext
  intro i
  exact (congrArg (coarseDagger _) (h i)).trans
    (coarseDagger_involutive _ (D.toLinearMap (polynomialRegular (FreeGroup.of i))))

theorem coarseDerivation_real_at_unitary (D E : CoarseDerivation A) (u : A)
    (hu : u * star u = 1) (hu' : star u * u = 1)
    (hE : coarseDerivationIsReal A E) (h : D.toLinearMap u = E.toLinearMap u) :
    D.toLinearMap (star u) = coarseDagger A (D.toLinearMap u) :=
  (coarseDerivation_agree_inverse D E u (star u) hu hu' h).trans
    ((hE u).trans (congrArg (coarseDagger A) h.symm))

theorem coarseDerivation_real_at_inner_generator (D : CoarseDerivation A)
    (Q : CoarseTensor A) (u : A) (hu : u * star u = 1) (hu' : star u * u = 1)
    (hQ : coarseDagger A Q = -Q)
    (h : D.toLinearMap u = coarseRight A Q u - coarseLeft A u Q) :
    D.toLinearMap (star u) = coarseDagger A (D.toLinearMap u) := by
  have hn : coarseDagger A (-Q) = -(-Q) :=
    (map_neg (coarseDagger A) Q).trans (congrArg Neg.neg hQ)
  exact coarseDerivation_real_at_unitary D (coarseInnerDerivation A (-Q)) u hu hu'
    (coarseInnerDerivation_real A (-Q) hn)
    (h.trans (coarseInnerDerivation_neg_apply Q u).symm)

theorem coarseDerivation_real_at_zero_generator (D : CoarseDerivation A)
    (u : A) (hu : u * star u = 1) (hu' : star u * u = 1) (h : D.toLinearMap u = 0) :
    D.toLinearMap (star u) = coarseDagger A (D.toLinearMap u) := by
  apply coarseDerivation_real_at_inner_generator D 0 u hu hu'
  · simp only [map_zero, neg_zero]
  · simpa only [coarseRight, coarseLeft, mul_zero, sub_self] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finiteCoboundaryKernelDerivation_real {ι : Type*} (i : ι)
    (x : FreeGroup ι →₀ ℝ) (K : CoarseTensor (reducedPolynomialCore (FreeGroup ι)))
    (hK : coarseDagger _ K = -K) :
    coarseDerivationIsReal _ (finiteCoboundaryKernelDerivation i x K) := by
  apply freePolynomialCore_real_of_generators
  intro j
  by_cases hji : j = i
  · subst j
    exact coarseDerivation_real_at_inner_generator (finiteCoboundaryKernelDerivation i x K)
      (finiteDiagonalTensor (FreeGroup ι) x * K) (polynomialRegular (FreeGroup.of i))
      (polynomialRegular_unitary (FreeGroup.of i)).1
      (polynomialRegular_unitary (FreeGroup.of i)).2
      (finiteDiagonalTensor_mul_skew x K hK) (finiteCoboundaryKernelDerivation_moving i x K)
  · exact coarseDerivation_real_at_zero_generator (finiteCoboundaryKernelDerivation i x K)
      (polynomialRegular (FreeGroup.of j)) (polynomialRegular_unitary (FreeGroup.of j)).1
      (polynomialRegular_unitary (FreeGroup.of j)).2
      (finiteCoboundaryKernelDerivation_fixed i j x K hji)

end CStarAbsorption
