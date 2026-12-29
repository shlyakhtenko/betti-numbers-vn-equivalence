import CStarAbsorption.DiagonalTensorBounds

/-! # Power bounds for represented polynomial-core derivations -/
namespace CStarAbsorption

open scoped TensorProduct
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

noncomputable def coarseDerivationSub {A : Type*} [Ring A] [Algebra ℂ A]
    (D E : CoarseDerivation A) : CoarseDerivation A where
  toLinearMap := D.toLinearMap - E.toLinearMap
  leibniz' a b := by
    simp only [LinearMap.sub_apply, D.leibniz', E.leibniz', coarseLeft, coarseRight,
      mul_sub]
    abel

theorem coarseDerivation_inverse_formula {A : Type*} [Ring A] [Algebra ℂ A]
    (D : CoarseDerivation A) (a b : A) (hab : a*b=1) (hba : b*a=1) :
    D.toLinearMap b = -coarseLeft A b (coarseRight A (D.toLinearMap a) b) := by
  have h := congrArg (coarseLeft A b) (D.leibniz' a b)
  rw [hab, coarseDerivation_one] at h
  have hadd : ∀ U V : CoarseTensor A,
      coarseLeft A b (U+V) = coarseLeft A b U + coarseLeft A b V :=
    fun U V => mul_add _ U V
  rw [hadd, coarseLeft_mul, hba, coarseLeft_one] at h
  have hz : coarseLeft A b (0 : CoarseTensor A) = 0 := mul_zero _
  rw [hz] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem coarseDerivation_map_leibniz {A B : Type*} [Ring A] [Algebra ℂ A]
    [Ring B] [Algebra ℂ B] (ρ : A →ₐ[ℂ] B) (D : CoarseDerivation A) (a b : A) :
    coarseTensorMap ρ.toLinearMap (D.toLinearMap (a*b)) =
      coarseLeft B (ρ a) (coarseTensorMap ρ.toLinearMap (D.toLinearMap b)) +
      coarseRight B (coarseTensorMap ρ.toLinearMap (D.toLinearMap a)) (ρ b) := by
  rw [D.leibniz', map_add, coarseTensorMap_left, coarseTensorMap_right]

theorem coarseDerivation_map_inverse {A B : Type*} [Ring A] [Algebra ℂ A]
    [Ring B] [Algebra ℂ B] (ρ : A →ₐ[ℂ] B) (D : CoarseDerivation A) (a b : A)
    (hab : a*b=1) (hba : b*a=1) :
    coarseTensorMap ρ.toLinearMap (D.toLinearMap b) =
      -coarseLeft B (ρ b) (coarseRight B
        (coarseTensorMap ρ.toLinearMap (D.toLinearMap a)) (ρ b)) := by
  rw [coarseDerivation_inverse_formula D a b hab hba, map_neg,
    coarseTensorMap_left, coarseTensorMap_right]

attribute [local irreducible] reducedPolynomialCore

noncomputable def representedCoreDerivative {G : Type*} [Group G]
    (D : CoarseDerivation (reducedPolynomialCore G)) :
    reducedPolynomialCore G →ₗ[ℂ] CoarseTensor (reducedGroupAlgebra G) :=
  (coarseTensorMap (reducedPolynomialCore G).subtype.toLinearMap).comp D.toLinearMap

theorem representedCoreDerivative_leibniz {G : Type*} [Group G]
    (D : CoarseDerivation (reducedPolynomialCore G)) (a b : reducedPolynomialCore G) :
    representedCoreDerivative D (a*b) =
      coarseLeft _ a.val (representedCoreDerivative D b) +
      coarseRight _ (representedCoreDerivative D a) b.val :=
  coarseDerivation_map_leibniz (reducedPolynomialCore G).subtype.toAlgHom D a b

noncomputable def coreDerivativeSize {G : Type*} [Group G]
    (D : CoarseDerivation (reducedPolynomialCore G)) (g : G) : ℝ :=
  rowColumnSize G (representedCoreDerivative D (polynomialRegular g))

theorem coreDerivativeSize_nonneg {G : Type*} [Group G]
    (D : CoarseDerivation (reducedPolynomialCore G)) (g : G) :
    0 ≤ coreDerivativeSize D g := rowColumnSize_nonneg _ _

theorem coreDerivativeSize_one {G : Type*} [Group G]
    (D : CoarseDerivation (reducedPolynomialCore G)) : coreDerivativeSize D 1 = 0 := by
  unfold coreDerivativeSize representedCoreDerivative
  rw [polynomialRegular_one, LinearMap.comp_apply, coarseDerivation_one, map_zero,
    rowColumnSize_zero]

theorem coreDerivativeSize_mul_le {G : Type*} [Group G]
    (D : CoarseDerivation (reducedPolynomialCore G)) (g h : G) :
    coreDerivativeSize D (g*h) ≤ coreDerivativeSize D g + coreDerivativeSize D h := by
  unfold coreDerivativeSize
  rw [polynomialRegular_mul, representedCoreDerivative_leibniz]
  apply (rowColumnSize_add_le _ _ _).trans
  have hl := rowColumnSize_outer_left (regularElement g)
    (representedCoreDerivative D (polynomialRegular h))
  have hr := rowColumnSize_outer_right (regularElement h)
    (representedCoreDerivative D (polynomialRegular g))
  have hl' := hl.trans (mul_le_mul_of_nonneg_right (regularElement_norm_le_one g)
    (rowColumnSize_nonneg _ _))
  have hr' := hr.trans (mul_le_mul_of_nonneg_left (regularElement_norm_le_one h)
    (rowColumnSize_nonneg _ _))
  simpa only [one_mul, mul_one, add_comm] using add_le_add hl' hr'

theorem coreDerivativeSize_pow_le {G : Type*} [Group G]
    (D : CoarseDerivation (reducedPolynomialCore G)) (g : G) (n : ℕ) :
    coreDerivativeSize D (g^n) ≤ n * coreDerivativeSize D g := by
  induction n with
  | zero => simp only [pow_zero, coreDerivativeSize_one, Nat.cast_zero, zero_mul, le_refl]
  | succ n ih =>
    calc
      coreDerivativeSize D (g^(n+1)) ≤ coreDerivativeSize D (g^n) + coreDerivativeSize D g :=
        by rw [pow_succ]; exact coreDerivativeSize_mul_le D _ _
      _ ≤ ((n+1 : ℕ) : ℝ) * coreDerivativeSize D g := by push_cast; nlinarith

theorem representedCoreDerivative_inverse {G : Type*} [Group G]
    (D : CoarseDerivation (reducedPolynomialCore G)) (g : G) :
    representedCoreDerivative D (polynomialRegular g⁻¹) =
      -coarseLeft _ (regularElement g⁻¹) (coarseRight _
        (representedCoreDerivative D (polynomialRegular g)) (regularElement g⁻¹)) := by
  have hab : polynomialRegular g * polynomialRegular g⁻¹ = 1 :=
    (polynomialRegular_mul g g⁻¹).symm.trans
      ((congrArg polynomialRegular (mul_inv_cancel g)).trans (polynomialRegular_one G))
  have hba : polynomialRegular g⁻¹ * polynomialRegular g = 1 :=
    (polynomialRegular_mul g⁻¹ g).symm.trans
      ((congrArg polynomialRegular (inv_mul_cancel g)).trans (polynomialRegular_one G))
  exact coarseDerivation_map_inverse (reducedPolynomialCore G).subtype.toAlgHom
    D (polynomialRegular g) (polynomialRegular g⁻¹) hab hba

theorem coreDerivativeSize_inv_le {G : Type*} [Group G]
    (D : CoarseDerivation (reducedPolynomialCore G)) (g : G) :
    coreDerivativeSize D g⁻¹ ≤ coreDerivativeSize D g := by
  unfold coreDerivativeSize
  rw [representedCoreDerivative_inverse]
  have hneg : ∀ U : CoarseTensor (reducedGroupAlgebra G),
      rowColumnSize G (-U) = rowColumnSize G U := by
    intro U
    simp only [rowColumnSize, map_neg, norm_neg]
  rw [hneg]
  have hr := rowColumnSize_outer_right (regularElement g⁻¹)
    (representedCoreDerivative D (polynomialRegular g))
  have hr' := hr.trans (mul_le_mul_of_nonneg_left (regularElement_norm_le_one g⁻¹)
    (rowColumnSize_nonneg _ _))
  have hl := rowColumnSize_outer_left (regularElement g⁻¹)
    (coarseRight _ (representedCoreDerivative D (polynomialRegular g)) (regularElement g⁻¹))
  have hl' := hl.trans (mul_le_mul_of_nonneg_right (regularElement_norm_le_one g⁻¹)
    (rowColumnSize_nonneg _ _))
  simpa only [one_mul, mul_one] using hl'.trans (by simpa only [one_mul, mul_one] using hr')

theorem coreDerivativeSize_zpow_le {G : Type*} [Group G]
    (D : CoarseDerivation (reducedPolynomialCore G)) (g : G) (n : ℤ) :
    coreDerivativeSize D (g^n) ≤ n.natAbs * coreDerivativeSize D g := by
  cases n with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast, Int.natAbs_natCast] using coreDerivativeSize_pow_le D g n
  | negSucc n =>
    rw [zpow_negSucc]
    exact (coreDerivativeSize_inv_le D (g^(n+1))).trans (coreDerivativeSize_pow_le D g (n+1))

theorem coreDerivativeSize_laurent_sum_le {G : Type*} [Group G]
    (D : CoarseDerivation (reducedPolynomialCore G)) (g : G) (p : ℤ →₀ ℂ) :
    rowColumnSize G (representedCoreDerivative D
      (∑ n ∈ p.support, p n • polynomialRegular (g^n))) ≤
      (∑ n ∈ p.support, ‖p n‖ * (n.natAbs : ℝ)) * coreDerivativeSize D g := by
  rw [map_sum]
  calc
    _ ≤ ∑ n ∈ p.support, rowColumnSize G
        (representedCoreDerivative D (p n • polynomialRegular (g^n))) :=
      rowColumnSize_finite_sum_le _ _
    _ = ∑ n ∈ p.support, ‖p n‖ * coreDerivativeSize D (g^n) := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [map_smul, rowColumnSize_smul]
      rfl
    _ ≤ ∑ n ∈ p.support, ‖p n‖ * ((n.natAbs : ℝ) * coreDerivativeSize D g) := by
      apply Finset.sum_le_sum
      intro n hn
      exact mul_le_mul_of_nonneg_left (coreDerivativeSize_zpow_le D g n) (norm_nonneg _)
    _ = _ := by rw [Finset.sum_mul]; simp only [mul_assoc]

end CStarAbsorption
