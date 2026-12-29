import CStarAbsorption.TorusCoefficientBounds
import CStarAbsorption.RowColumnSpace

/-! # Row-column bounds for shifted finite diagonal tensors -/
namespace CStarAbsorption

open MulOpposite Complementation
open scoped TensorProduct

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

theorem regularElement_mul_eq {G : Type*} [Group G] (g h : G) :
    regularElement g * regularElement h = regularElement (g*h) :=
  ((regularElementMonoidHom G).map_mul g h).symm

theorem regularElement_star_self {G : Type*} [Group G] (g : G) :
    star (regularElement g) * regularElement g = 1 := by
  rw [regularElement_star, regularElement_mul_eq, inv_mul_cancel]
  exact (regularElementMonoidHom G).map_one

theorem regularElement_self_star {G : Type*} [Group G] (g : G) :
    regularElement g * star (regularElement g) = 1 := by
  rw [regularElement_star, regularElement_mul_eq, mul_inv_cancel]
  exact (regularElementMonoidHom G).map_one

theorem canonicalTrace_regular_star_mul {G : Type*} [Group G] [DecidableEq G] (g h : G) :
    canonicalTrace G (star (regularElement g) * regularElement h) =
      if g = h then 1 else 0 := by
  rw [regularElement_star, regularElement_mul_eq, canonicalTrace_regularElement]
  simp only [inv_mul_eq_one]

theorem canonicalTrace_regular_mul_star {G : Type*} [Group G] [DecidableEq G] (g h : G) :
    canonicalTrace G (regularElement g * star (regularElement h)) =
      if g = h then 1 else 0 := by
  rw [regularElement_star, regularElement_mul_eq, canonicalTrace_regularElement]
  simp only [mul_inv_eq_one]

theorem canonicalTrace_scaled_regular_inner {G : Type*} [Group G] [DecidableEq G]
    (a b : ℂ) (g h : G) :
    canonicalTrace G (star (a • regularElement g) * (b • regularElement h)) =
      star a * b * (if g = h then 1 else 0) := by
  simp only [star_smul, smul_mul_assoc, mul_smul_comm, map_smul,
    canonicalTrace_regular_star_mul, smul_eq_mul, mul_assoc]
  ring

noncomputable def shiftedDiagonalTensor {G : Type*} [Group G]
    (x : G →₀ ℝ) (a b : G) : CoarseTensor (reducedGroupAlgebra G) :=
  ∑ g ∈ x.support, ((x g : ℂ) • regularElement (g*a)) ⊗ₜ[ℂ] op (regularElement (b*g⁻¹))

theorem shiftedDiagonal_column_term {G : Type*} [Group G] [DecidableEq G]
    (x : G →₀ ℝ) (a b g h : G) :
    canonicalTrace G (star ((x g : ℂ) • regularElement (g*a)) *
      ((x h : ℂ) • regularElement (h*a))) •
      (star (regularElement (b*g⁻¹)) * regularElement (b*h⁻¹)) =
      if g = h then ((x g : ℂ)^2) • (1 : reducedGroupAlgebra G) else 0 := by
  rw [canonicalTrace_scaled_regular_inner]
  by_cases he : g = h
  · subst h
    simp [regularElement_star_self, pow_two]
  · have hga : g*a ≠ h*a := fun h => he (mul_right_cancel h)
    simp [he, hga]

theorem shiftedDiagonal_row_term {G : Type*} [Group G] [DecidableEq G]
    (x : G →₀ ℝ) (a b g h : G) :
    canonicalTrace G (regularElement (b*g⁻¹) * star (regularElement (b*h⁻¹))) •
      (((x g : ℂ) • regularElement (g*a)) * star ((x h : ℂ) • regularElement (h*a))) =
      if g = h then ((x g : ℂ)^2) • (1 : reducedGroupAlgebra G) else 0 := by
  rw [canonicalTrace_regular_mul_star]
  by_cases he : g = h
  · subst h
    simp only [if_true, one_mul, star_smul, smul_mul_assoc, mul_smul_comm,
      regularElement_self_star, smul_smul, Complex.star_def, Complex.conj_ofReal, pow_two]
  · have hb : b*g⁻¹ ≠ b*h⁻¹ := fun h => he (inv_injective (mul_left_cancel h))
    simp [he, hb]

theorem shiftedDiagonal_gram_sum {G : Type*} [Group G] [DecidableEq G] (x : G →₀ ℝ) :
    (∑ g ∈ x.support, ∑ h ∈ x.support,
      if g = h then ((x g : ℂ)^2) • (1 : reducedGroupAlgebra G) else 0) =
      ((∑ g ∈ x.support, (x g)^2 : ℝ) : ℂ) • (1 : reducedGroupAlgebra G) := by
  simp only [Complex.ofReal_sum, Complex.ofReal_pow, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro g hg
  simp only [Finset.sum_ite_eq, if_pos hg]

theorem rowColumnSize_shiftedDiagonal {G : Type*} [Group G] [DecidableEq G]
    (x : G →₀ ℝ) (a b : G) :
    rowColumnSize G (shiftedDiagonalTensor x a b) = 2 * ‖realFiniteVector G x‖ := by
  unfold shiftedDiagonalTensor
  rw [rowColumnSize_sum]
  simp_rw [shiftedDiagonal_column_term, shiftedDiagonal_row_term]
  rw [shiftedDiagonal_gram_sum]
  have hs : 0 ≤ ∑ g ∈ x.support, (x g)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have h1 : ‖(1 : reducedGroupAlgebra G)‖ = 1 := by
    change ‖(1 : GroupHilbert G →L[ℂ] GroupHilbert G)‖ = 1
    apply le_antisymm ContinuousLinearMap.norm_id_le
    have h := (1 : GroupHilbert G →L[ℂ] GroupHilbert G).le_opNorm (groupDelta (1 : G))
    simpa only [ContinuousLinearMap.one_apply, groupDelta_norm, mul_one] using h
  rw [norm_smul, h1, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hs, ← realFiniteVector_norm_sq, Real.sqrt_sq (norm_nonneg _), two_mul]

theorem finiteDiagonalTensor_complex_sum {G : Type*} [Group G] (x : G →₀ ℝ) :
    finiteDiagonalTensor G x = ∑ g ∈ x.support, (x g : ℂ) •
      (polynomialRegular g ⊗ₜ[ℂ] op (polynomialRegular g⁻¹)) := by
  unfold finiteDiagonalTensor
  change (∑ g ∈ x.support, x g • diagonalPolynomialTensor G g) = _
  apply Finset.sum_congr rfl
  intro g hg
  unfold diagonalPolynomialTensor
  exact (IsScalarTower.algebraMap_smul ℂ (x g)
    (polynomialRegular g ⊗ₜ[ℂ] op (polynomialRegular g⁻¹))).symm

theorem coarseTensorMap_sum_tmul_mul {A B I : Type*}
    [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (ρ : A →ₐ[ℂ] B) (s : Finset I) (c : I → ℂ) (u v : I → A) (a b : A) :
    coarseTensorMap ρ.toLinearMap ((∑ i ∈ s, c i • (u i ⊗ₜ[ℂ] op (v i))) *
      (a ⊗ₜ[ℂ] op b)) =
      ∑ i ∈ s, c i • ((ρ (u i) * ρ a) ⊗ₜ[ℂ] op (ρ b * ρ (v i))) := by
  simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, coarseTensor_mul,
    coarseTensorMap_tmul, AlgHom.toLinearMap_apply, map_mul]

attribute [local irreducible] reducedPolynomialCore

theorem finiteDiagonalTensor_shift_map {G : Type*} [Group G]
    (x : G →₀ ℝ) (a b : G) :
    coarseTensorMap (reducedPolynomialCore G).subtype.toLinearMap
      (finiteDiagonalTensor G x * (polynomialRegular a ⊗ₜ[ℂ] op (polynomialRegular b))) =
      shiftedDiagonalTensor x a b := by
  refine (congrArg (fun U : CoarseTensor (reducedPolynomialCore G) =>
    coarseTensorMap (reducedPolynomialCore G).subtype.toLinearMap
      (U * (polynomialRegular a ⊗ₜ[ℂ] op (polynomialRegular b))))
        (finiteDiagonalTensor_complex_sum x)).trans ?_
  refine (coarseTensorMap_sum_tmul_mul
    (A := reducedPolynomialCore G) (B := reducedGroupAlgebra G) (I := G)
    (reducedPolynomialCore G).subtype.toAlgHom
    x.support (fun g => (x g : ℂ)) polynomialRegular
    (fun g => polynomialRegular g⁻¹) (polynomialRegular a) (polynomialRegular b)).trans ?_
  change (∑ g ∈ x.support, (x g : ℂ) •
    ((regularElement g * regularElement a) ⊗ₜ[ℂ]
      op (regularElement b * regularElement g⁻¹))) = _
  unfold shiftedDiagonalTensor
  simp only [regularElement_mul_eq, TensorProduct.smul_tmul']

theorem finiteDiagonalTensor_kernel_map {G : Type*} [Group G]
    (x : G →₀ ℝ) (w : G) (c : (ℤ × ℤ) →₀ ℂ) :
    coarseTensorMap (reducedPolynomialCore G).subtype.toLinearMap
      (finiteDiagonalTensor G x * polynomialTensorSynthesis w c) =
      ∑ p ∈ c.support, c p • shiftedDiagonalTensor x (w^p.1) (w^p.2) := by
  change coarseTensorMap (reducedPolynomialCore G).subtype.toLinearMap
    (finiteDiagonalTensor G x * (∑ p ∈ c.support, c p •
      (polynomialRegular (w^p.1) ⊗ₜ[ℂ] op (polynomialRegular (w^p.2))))) = _
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul,
    finiteDiagonalTensor_shift_map]

theorem rowColumnSize_finite_sum_le {G I : Type*} [Group G] (s : Finset I)
    (U : I → CoarseTensor (reducedGroupAlgebra G)) :
    rowColumnSize G (∑ i ∈ s, U i) ≤ ∑ i ∈ s, rowColumnSize G (U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, rowColumnSize_zero, le_refl]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (rowColumnSize_add_le G _ _).trans (add_le_add (le_refl _) ih)

theorem finiteDiagonalTensor_kernel_rowColumn_bound {G : Type*} [Group G] [DecidableEq G]
    (x : G →₀ ℝ) (w : G) (c : (ℤ × ℤ) →₀ ℂ) :
    rowColumnSize G (coarseTensorMap (reducedPolynomialCore G).subtype.toLinearMap
      (finiteDiagonalTensor G x * polynomialTensorSynthesis w c)) ≤
      2 * ‖realFiniteVector G x‖ * torusCoefficientMass c := by
  rw [finiteDiagonalTensor_kernel_map]
  apply (rowColumnSize_finite_sum_le c.support _).trans_eq
  simp only [rowColumnSize_smul, rowColumnSize_shiftedDiagonal]
  change (∑ p ∈ c.support, ‖c p‖ * (2 * ‖realFiniteVector G x‖)) =
    2 * ‖realFiniteVector G x‖ * ∑ p ∈ c.support, ‖c p‖
  rw [← Finset.sum_mul, mul_comm]

theorem regularElement_norm_le_one {G : Type*} [Group G] (g : G) :
    ‖regularElement g‖ ≤ 1 := by
  change ‖leftRegularOperator g‖ ≤ 1
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro ξ
  change ‖leftRegular g ξ‖ ≤ 1 * ‖ξ‖
  rw [(leftRegular g).norm_map, one_mul]

theorem rowColumnSize_sub_le {G : Type*} [Group G]
    (U V : CoarseTensor (reducedGroupAlgebra G)) :
    rowColumnSize G (U-V) ≤ rowColumnSize G U + rowColumnSize G V := by
  simp only [rowColumnSize, map_sub]
  have hc := norm_sub_le (creationTensor G U) (creationTensor G V)
  have ha := norm_sub_le (annihilationTensor G U) (annihilationTensor G V)
  linarith

theorem rowColumnSize_regular_commutator {G : Type*} [Group G]
    (U : CoarseTensor (reducedGroupAlgebra G)) (g : G) :
    rowColumnSize G (coarseRight _ U (regularElement g) -
      coarseLeft _ (regularElement g) U) ≤ 2 * rowColumnSize G U := by
  have hr := rowColumnSize_outer_right (regularElement g) U
  have hl := rowColumnSize_outer_left (regularElement g) U
  have hn := regularElement_norm_le_one g
  have hu := rowColumnSize_nonneg G U
  have hc := rowColumnSize_sub_le (coarseRight _ U (regularElement g))
    (coarseLeft _ (regularElement g) U)
  nlinarith

theorem coarseTensorMap_commutator {A B : Type*}
    [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (ρ : A →ₐ[ℂ] B) (U : CoarseTensor A) (a : A) :
    coarseTensorMap ρ.toLinearMap (coarseRight A U a - coarseLeft A a U) =
      coarseRight B (coarseTensorMap ρ.toLinearMap U) (ρ a) -
        coarseLeft B (ρ a) (coarseTensorMap ρ.toLinearMap U) := by
  rw [map_sub, coarseTensorMap_right, coarseTensorMap_left]

theorem polynomialCore_commutator_rowColumn_bound {G : Type*} [Group G]
    (Q : CoarseTensor (reducedPolynomialCore G)) (g : G) :
    rowColumnSize G (coarseTensorMap (reducedPolynomialCore G).subtype.toLinearMap
      (coarseRight _ Q (polynomialRegular g) - coarseLeft _ (polynomialRegular g) Q)) ≤
      2 * rowColumnSize G (coarseTensorMap (reducedPolynomialCore G).subtype.toLinearMap Q) := by
  have he := coarseTensorMap_commutator (reducedPolynomialCore G).subtype.toAlgHom Q (polynomialRegular g)
  exact (congrArg (rowColumnSize G) he).le.trans (rowColumnSize_regular_commutator _ g)

theorem finiteCoboundary_moving_rowColumn_bound {ι : Type*}
    (i : ι) (x : FreeGroup ι →₀ ℝ) (K : CoarseTensor (reducedPolynomialCore (FreeGroup ι))) :
    rowColumnSize (FreeGroup ι)
      (coarseTensorMap (reducedPolynomialCore (FreeGroup ι)).subtype.toLinearMap
        ((finiteCoboundaryKernelDerivation i x K).toLinearMap (polynomialRegular (FreeGroup.of i)))) ≤
      2 * rowColumnSize (FreeGroup ι)
        (coarseTensorMap (reducedPolynomialCore (FreeGroup ι)).subtype.toLinearMap
          (finiteDiagonalTensor (FreeGroup ι) x * K)) := by
  exact (congrArg (fun U => rowColumnSize (FreeGroup ι)
    (coarseTensorMap (reducedPolynomialCore (FreeGroup ι)).subtype.toLinearMap U))
      (finiteCoboundaryKernelDerivation_moving i x K)).le.trans
        (polynomialCore_commutator_rowColumn_bound _ (FreeGroup.of i))

theorem diagonalCoefficient_numerical_bounds (q d ρ A m : ℝ)
    (hQ : q ≤ 2*ρ*m) (hD : d ≤ 2*q) (hm : m ≤ 4*A) (hρ : 0 ≤ ρ) :
    q ≤ 8*A*ρ ∧ d ≤ 16*A*ρ := by
  constructor <;> nlinarith

theorem finiteCoboundary_polynomial_kernel_bounds {ι : Type*} [DecidableEq (FreeGroup ι)]
    (i : ι) (x : FreeGroup ι →₀ ℝ) (w : FreeGroup ι) (c : (ℤ × ℤ) →₀ ℂ)
    (A : ℝ) (hc : torusCoefficientMass c ≤ 4*A) :
    rowColumnSize (FreeGroup ι)
      (coarseTensorMap (reducedPolynomialCore (FreeGroup ι)).subtype.toLinearMap
        (finiteDiagonalTensor (FreeGroup ι) x * polynomialTensorSynthesis w c)) ≤
      8*A*‖realFiniteVector (FreeGroup ι) x‖ ∧
    rowColumnSize (FreeGroup ι)
      (coarseTensorMap (reducedPolynomialCore (FreeGroup ι)).subtype.toLinearMap
        ((finiteCoboundaryKernelDerivation i x (polynomialTensorSynthesis w c)).toLinearMap
          (polynomialRegular (FreeGroup.of i)))) ≤ 16*A*‖realFiniteVector (FreeGroup ι) x‖ := by
  exact diagonalCoefficient_numerical_bounds _ _ _ _ _
    (finiteDiagonalTensor_kernel_rowColumn_bound x w c)
    (finiteCoboundary_moving_rowColumn_bound i x (polynomialTensorSynthesis w c))
    hc (norm_nonneg _)

end CStarAbsorption
