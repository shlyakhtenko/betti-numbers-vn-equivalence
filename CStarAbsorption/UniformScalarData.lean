import CStarAbsorption.ScalarCoefficientData

namespace CStarAbsorption
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000
attribute [local irreducible] reducedPolynomialCore

theorem exists_uniform_scalar_coefficient_data (G : Type*) [Group G] [DecidableEq G]
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (q : torusCharacterAlgebra) (c : (ℤ × ℤ) →₀ ℂ) (p : ℤ →₀ ℂ),
      bundledCharacterSynthesis c = q ∧
      circleCharacterSynthesis p = characterMarginal q.val ∧
      (∀ z, (q.val z).im = 0) ∧ (∀ z, q.val z.swap = -q.val z) ∧
      ∀ w : G, orderOf w = 0 →
        rowColumnSize G
          (representedCoreDerivative (coarseInnerDerivation _ (polynomialTensorSynthesis w c))
            (polynomialKernelMarginal w q) - 1) < ε :=
  (exists_character_kernel_small_rowColumn ε hε).elim (fun f hf =>
    (bundledCharacterSynthesis_surjective ⟨f, hf.1⟩).elim (fun c hc =>
      (circleCharacterSynthesis_polynomial_surjective (characterMarginal f)
        (characterMarginal_mem hf.1)).elim (fun p hp =>
          ⟨⟨f, hf.1⟩, c, p, hc, hp, hf.2.1, hf.2.2.1,
            fun w hw => (polynomialTensorSynthesis_residual_eq w hw ⟨f, hf.1⟩ c hc).trans_lt
              ((characterTensor_derivation_residual_bound w hw ⟨f, hf.1⟩
                (characterMarginal f) (characterMarginal_mem hf.1)).trans_lt hf.2.2.2)⟩)))

theorem exists_common_positive_tolerance (B C ε : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hε : 0 < ε) : ∃ η : ℝ, 0 < η ∧ η < 1/4 ∧ B*η < ε ∧ C*η < ε := by
  obtain ⟨r, hr, hbound⟩ := exists_pos_mul_lt hε (B+C+1)
  refine ⟨min r (1/8), lt_min hr (by norm_num), ?_, ?_, ?_⟩
  all_goals nlinarith [min_le_right r (1/8 : ℝ),
    mul_le_mul_of_nonneg_left (min_le_left r (1/8 : ℝ)) hB,
    mul_le_mul_of_nonneg_left (min_le_left r (1/8 : ℝ)) hC,
    mul_nonneg hB hr.le, mul_nonneg hC hr.le]

end CStarAbsorption
