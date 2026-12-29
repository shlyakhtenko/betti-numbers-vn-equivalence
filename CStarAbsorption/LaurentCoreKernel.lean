import CStarAbsorption.CocycleResidualComparison

/-! # The Laurent kernel identity in the polynomial-core tensor -/
namespace CStarAbsorption
open MulOpposite
open scoped TensorProduct
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

theorem diagonal_character_shift {A G : Type*} [Ring A] [Algebra ℂ A] [Group G]
    (ρ : G →* A) (w : G) (j k : ℤ) :
    (ρ w ⊗ₜ[ℂ] op (ρ w⁻¹) : CoarseTensor A) *
      (ρ (w^j) ⊗ₜ[ℂ] op (ρ (w^k))) =
        ρ (w^(j+1)) ⊗ₜ[ℂ] op (ρ (w^(k-1))) := by
  simp only [coarseTensor_mul, ← map_mul, zpow_sub, zpow_add, zpow_one]
  rw [(Commute.self_zpow w j).eq]

theorem laurent_coefficients_linear_combination {A : Type*} [Ring A] [Algebra ℂ A]
    (T : A) (V : ℤ × ℤ → A)
    (hV : ∀ p, T * V p = V (p.1+1,p.2-1)) (c : (ℤ × ℤ) →₀ ℂ) :
    Finsupp.linearCombination ℂ V (laurentKernelCoefficients c) =
      T * Finsupp.linearCombination ℂ V c - Finsupp.linearCombination ℂ V c := by
  simp only [laurentKernelCoefficients, map_sum, map_sub, Finsupp.linearCombination_single]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum,
    mul_smul_comm, hV, Finset.sum_sub_distrib]

theorem polynomialTensorSynthesis_laurent_kernel {G : Type*} [Group G]
    (w : G) (c : (ℤ × ℤ) →₀ ℂ) :
    polynomialTensorSynthesis w (laurentKernelCoefficients c) =
      diagonalPolynomialTensor G w * polynomialTensorSynthesis w c -
        polynomialTensorSynthesis w c := by
  apply laurent_coefficients_linear_combination
  simpa only [diagonalPolynomialTensor, polynomialRegularMonoidHom] using
    (fun p : ℤ × ℤ => diagonal_character_shift (polynomialRegularMonoidHom G) w p.1 p.2)

theorem laurent_residual_numerical_bound (θ m k A : ℝ) (hθ : 0 ≤ θ)
    (hk : k ≤ 2*m) (hm : m ≤ 2*A) : 2*θ*k ≤ 8*A*θ := by
  nlinarith

attribute [local irreducible] reducedPolynomialCore

noncomputable def laurentCocycleComparison {ι : Type*}
    (v : ι → FreeGroup ι →₀ ℝ) (w : FreeGroup ι) (c : (ℤ × ℤ) →₀ ℂ) :
    CoarseDerivation (reducedPolynomialCore (FreeGroup ι)) :=
  coarseDerivationSub
    (coarseDerivationRightMul _ (finiteCocycleCoreDerivation v)
      (polynomialTensorSynthesis w (laurentKernelCoefficients c)))
    (coarseInnerDerivation _ (polynomialTensorSynthesis w c))

theorem laurentCocycleComparison_generator_bound {ι : Type*} [DecidableEq (FreeGroup ι)]
    (v : ι → FreeGroup ι →₀ ℝ) (w : FreeGroup ι) (c : (ℤ × ℤ) →₀ ℂ)
    (A : ℝ) (hc : torusCoefficientMass c ≤ 2*A) :
    coreDerivativeSize (laurentCocycleComparison v w c) w ≤
      8*A*‖realFiniteVector (FreeGroup ι)
        (finiteSupportFreeCocycle v w - Finsupp.single 1 1)‖ :=
  (finiteCocycle_inner_generator_bound v w (polynomialTensorSynthesis w c)
    (laurentKernelCoefficients c) (polynomialTensorSynthesis_laurent_kernel w c)).trans
      (laurent_residual_numerical_bound _ _ _ A (norm_nonneg _)
        (laurentKernelCoefficients_mass_le c) hc)

theorem laurentCocycleComparison_polynomial_bound {ι : Type*} [DecidableEq (FreeGroup ι)]
    (v : ι → FreeGroup ι →₀ ℝ) (w : FreeGroup ι) (c : (ℤ × ℤ) →₀ ℂ)
    (p : ℤ →₀ ℂ) (A : ℝ) (hc : torusCoefficientMass c ≤ 2*A) :
    rowColumnSize (FreeGroup ι)
      (representedCoreDerivative (laurentCocycleComparison v w c)
        (∑ n ∈ p.support, p n • polynomialRegular (w^n))) ≤
      (∑ n ∈ p.support, ‖p n‖ * (n.natAbs : ℝ)) *
        (8*A*‖realFiniteVector (FreeGroup ι)
          (finiteSupportFreeCocycle v w - Finsupp.single 1 1)‖) :=
  (coreDerivativeSize_laurent_sum_le _ w p).trans
    (mul_le_mul_of_nonneg_left (laurentCocycleComparison_generator_bound v w c A hc)
      (Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (Nat.cast_nonneg _))))

theorem polynomial_laurent_sum_map {G : Type*} [Group G] (w : G) (p : ℤ →₀ ℂ) :
    (reducedPolynomialCore G).subtype (∑ n ∈ p.support, p n • polynomialRegular (w^n)) =
      groupCircleCalculus w (circleCharacterSynthesis p) := by
  simp only [circleCharacterSynthesis, Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum, map_smul, groupCircleCalculus_character]
  rfl

theorem polynomial_laurent_sum_eq_marginal {G : Type*} [Group G]
    (w : G) (p : ℤ →₀ ℂ) (q : torusCharacterAlgebra)
    (hp : circleCharacterSynthesis p = characterMarginal q.val) :
    (∑ n ∈ p.support, p n • polynomialRegular (w^n)) = polynomialKernelMarginal w q :=
  Subtype.val_injective ((polynomial_laurent_sum_map w p).trans
    (congrArg (groupCircleCalculus w) hp))

theorem laurentCocycleComparison_marginal_bound {ι : Type*} [DecidableEq (FreeGroup ι)]
    (v : ι → FreeGroup ι →₀ ℝ) (w : FreeGroup ι) (c : (ℤ × ℤ) →₀ ℂ)
    (p : ℤ →₀ ℂ) (q : torusCharacterAlgebra)
    (hp : circleCharacterSynthesis p = characterMarginal q.val)
    (A : ℝ) (hc : torusCoefficientMass c ≤ 2*A) :
    rowColumnSize (FreeGroup ι)
      (representedCoreDerivative (laurentCocycleComparison v w c)
        (polynomialKernelMarginal w q)) ≤
      (∑ n ∈ p.support, ‖p n‖ * (n.natAbs : ℝ)) *
        (8*A*‖realFiniteVector (FreeGroup ι)
          (finiteSupportFreeCocycle v w - Finsupp.single 1 1)‖) := by
  simpa only [polynomial_laurent_sum_eq_marginal w p q hp] using
    laurentCocycleComparison_polynomial_bound v w c p A hc

end CStarAbsorption
