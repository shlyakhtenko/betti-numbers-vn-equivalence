import CStarAbsorption.WeightedMarginalCharacters

/-! # Finite coefficient correction of weighted marginals -/
namespace CStarAbsorption

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

noncomputable def circleCharacterSynthesis : (ℤ →₀ ℂ) →ₗ[ℂ] C(UnitAddCircle, ℂ) :=
  Finsupp.linearCombination ℂ (fun n => fourier n)

noncomputable def marginalCorrectionCharacter (n : ℤ) : torusCharacterAlgebra :=
  (1/2 : ℂ) • (bundledTorusCharacter (n,0) - bundledTorusCharacter (0,n))

noncomputable def finiteMarginalCorrection : (ℤ →₀ ℂ) →ₗ[ℂ] torusCharacterAlgebra :=
  Finsupp.linearCombination ℂ marginalCorrectionCharacter

theorem marginalCorrectionCharacter_apply (n : ℤ) (z : UnitAddCircle × UnitAddCircle) :
    (marginalCorrectionCharacter n).val z = (fourier n z.1 - fourier n z.2)/2 := by
  simp [marginalCorrectionCharacter, bundledTorusCharacter, torusCharacter_apply,
    div_eq_mul_inv, mul_comm]

theorem finiteMarginalCorrection_apply (r : ℤ →₀ ℂ)
    (z : UnitAddCircle × UnitAddCircle) :
    (finiteMarginalCorrection r).val z =
      (circleCharacterSynthesis r z.1 - circleCharacterSynthesis r z.2)/2 := by
  change (torusCharacterAlgebra.subtype.toLinearMap
    (∑ n ∈ r.support, r n • marginalCorrectionCharacter n)) z = _
  simp only [map_sum, map_smul, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
    smul_eq_mul]
  change (∑ n ∈ r.support, r n * (marginalCorrectionCharacter n).val z) = _
  simp_rw [marginalCorrectionCharacter_apply]
  change (∑ n ∈ r.support, r n * ((fourier n z.1 - fourier n z.2)/2)) =
    ((∑ n ∈ r.support, r n • fourier n) z.1 -
      (∑ n ∈ r.support, r n • fourier n) z.2)/2
  simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  simp only [← mul_div_assoc, mul_sub, ← Finset.sum_div, Finset.sum_sub_distrib]

theorem finiteMarginalCorrection_antisymmetric (r : ℤ →₀ ℂ)
    (z : UnitAddCircle × UnitAddCircle) :
    (finiteMarginalCorrection r).val z.swap = -(finiteMarginalCorrection r).val z := by
  simp only [finiteMarginalCorrection_apply, Prod.fst_swap, Prod.snd_swap]
  ring

theorem finiteMarginalCorrection_real (r : ℤ →₀ ℂ)
    (hr : ∀ z, (circleCharacterSynthesis r z).im = 0)
    (z : UnitAddCircle × UnitAddCircle) : ((finiteMarginalCorrection r).val z).im = 0 := by
  rw [finiteMarginalCorrection_apply]
  simp [hr]

noncomputable def cyclicCorrectionDenominator (γ : ℤ →₀ ℝ) (n : ℤ) : ℝ :=
  γ 0 - (γ n + γ (-n))/2

theorem cyclicCorrectionDenominator_neg (γ : ℤ →₀ ℝ) (n : ℤ) :
    cyclicCorrectionDenominator γ (-n) = cyclicCorrectionDenominator γ n := by
  simp only [cyclicCorrectionDenominator, neg_neg, add_comm]

theorem weightedMarginal_correction_character (γ : ℤ →₀ ℝ) (n : ℤ) :
    weightedCharacterMarginal γ (marginalCorrectionCharacter n) =
      (cyclicCorrectionDenominator γ n : ℂ) • fourier n := by
  change kernelMarginalLinear (cyclicRealWeight γ)
    ((1/2 : ℂ) • (bundledTorusCharacter (n,0) - bundledTorusCharacter (0,n))) = _
  rw [map_smul, map_sub (kernelMarginalLinear (cyclicRealWeight γ))
    (bundledTorusCharacter (n,0)) (bundledTorusCharacter (0,n))]
  change (1/2 : ℂ) • (weightedCharacterMarginal γ (bundledTorusCharacter (n,0)) -
    weightedCharacterMarginal γ (bundledTorusCharacter (0,n))) = _
  rw [weightedCharacterMarginal_character, weightedCharacterMarginal_character]
  ext z
  simp only [ContinuousMap.smul_apply, ContinuousMap.sub_apply, smul_eq_mul,
    neg_zero, add_zero, zero_add, cyclicCorrectionDenominator, Complex.ofReal_sub,
    Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_ofNat]
  ring

theorem weightedMarginal_finite_correction (γ : ℤ →₀ ℝ) (r : ℤ →₀ ℂ) :
    weightedCharacterMarginal γ (finiteMarginalCorrection r) =
      ∑ n ∈ r.support, (r n * (cyclicCorrectionDenominator γ n : ℂ)) • fourier n := by
  change kernelMarginalLinear (cyclicRealWeight γ)
    (∑ n ∈ r.support, r n • marginalCorrectionCharacter n) = _
  simp only [map_sum, map_smul]
  change (∑ n ∈ r.support, r n • weightedCharacterMarginal γ
    (marginalCorrectionCharacter n)) = _
  simp_rw [weightedMarginal_correction_character]
  ext z
  simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, mul_assoc]

noncomputable def dividedCorrectionCoefficients (γ : ℤ →₀ ℝ) (β : ℤ →₀ ℂ) : ℤ →₀ ℂ :=
  Finsupp.onFinset β.support (fun n => β n / (cyclicCorrectionDenominator γ n : ℂ))
    (fun n hn => Finsupp.mem_support_iff.mpr (by
      intro h
      exact hn (by simp only [h, zero_div])))

theorem dividedCorrectionCoefficients_apply (γ : ℤ →₀ ℝ) (β : ℤ →₀ ℂ) (n : ℤ) :
    dividedCorrectionCoefficients γ β n = β n / (cyclicCorrectionDenominator γ n : ℂ) :=
  Finsupp.onFinset_apply

theorem dividedCorrectionCoefficients_support (γ : ℤ →₀ ℝ) (β : ℤ →₀ ℂ)
    (hβ : β 0 = 0) (hd : ∀ n : ℤ, n ≠ 0 → cyclicCorrectionDenominator γ n ≠ 0) :
    (dividedCorrectionCoefficients γ β).support = β.support := by
  ext n
  simp only [Finsupp.mem_support_iff, dividedCorrectionCoefficients_apply]
  by_cases hn : n = 0
  · simp [hn, hβ]
  · simp [Complex.ofReal_ne_zero.mpr (hd n hn)]

theorem weightedMarginal_divided_correction (γ : ℤ →₀ ℝ) (β : ℤ →₀ ℂ)
    (hβ : β 0 = 0) (hd : ∀ n : ℤ, n ≠ 0 → cyclicCorrectionDenominator γ n ≠ 0) :
    weightedCharacterMarginal γ (finiteMarginalCorrection (dividedCorrectionCoefficients γ β)) =
      circleCharacterSynthesis β := by
  rw [weightedMarginal_finite_correction, dividedCorrectionCoefficients_support γ β hβ hd]
  change (∑ n ∈ β.support,
    (dividedCorrectionCoefficients γ β n * (cyclicCorrectionDenominator γ n : ℂ)) •
      fourier n) = ∑ n ∈ β.support, β n • fourier n
  apply Finset.sum_congr rfl
  intro n hn
  have hn0 : n ≠ 0 := by
    intro h
    exact (Finsupp.mem_support_iff.mp hn) (h ▸ hβ)
  rw [dividedCorrectionCoefficients_apply,
    div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hd n hn0))]

theorem cyclicCorrectionDenominator_lower (γ : ℤ →₀ ℝ) (θ : ℝ)
    (h0 : |γ 0 - 1| ≤ θ) (hs : ∀ n : ℤ, n ≠ 0 → |γ n| ≤ θ)
    (n : ℤ) (hn : n ≠ 0) : 1 - 2*θ ≤ cyclicCorrectionDenominator γ n := by
  have ha := (abs_le.mp h0).1
  have hb := (abs_le.mp (hs n hn)).2
  have hc := (abs_le.mp (hs (-n) (neg_ne_zero.mpr hn))).2
  dsimp [cyclicCorrectionDenominator]
  linarith

theorem cyclicCorrectionDenominator_gt_half (γ : ℤ →₀ ℝ) (θ : ℝ) (hθ : θ < 1/4)
    (h0 : |γ 0 - 1| ≤ θ) (hs : ∀ n : ℤ, n ≠ 0 → |γ n| ≤ θ)
    (n : ℤ) (hn : n ≠ 0) : 1/2 < cyclicCorrectionDenominator γ n := by
  have h := cyclicCorrectionDenominator_lower γ θ h0 hs n hn
  linarith

theorem dividedCorrectionCoefficients_conjugate (γ : ℤ →₀ ℝ) (β : ℤ →₀ ℂ)
    (hβ : ∀ n, β (-n) = star (β n)) (n : ℤ) :
    dividedCorrectionCoefficients γ β (-n) = star (dividedCorrectionCoefficients γ β n) := by
  simp only [dividedCorrectionCoefficients_apply, cyclicCorrectionDenominator_neg,
    hβ, star_div₀, Complex.star_def, Complex.conj_ofReal]

theorem weightedMarginal_exact_finite_correction (γ : ℤ →₀ ℝ) (q : torusCharacterAlgebra)
    (p : C(UnitAddCircle, ℂ)) (β : ℤ →₀ ℂ) (hβ : β 0 = 0)
    (he : circleCharacterSynthesis β = p - weightedCharacterMarginal γ q)
    (hd : ∀ n : ℤ, n ≠ 0 → cyclicCorrectionDenominator γ n ≠ 0) :
    weightedCharacterMarginal γ
      (q + finiteMarginalCorrection (dividedCorrectionCoefficients γ β)) = p := by
  change kernelMarginalLinear (cyclicRealWeight γ)
    (q + finiteMarginalCorrection (dividedCorrectionCoefficients γ β)) = p
  rw [map_add]
  change weightedCharacterMarginal γ q + weightedCharacterMarginal γ
    (finiteMarginalCorrection (dividedCorrectionCoefficients γ β)) = p
  rw [weightedMarginal_divided_correction γ β hβ hd, he]
  abel

theorem circleCharacterSynthesis_real (r : ℤ →₀ ℂ)
    (hr : ∀ n, r (-n) = star (r n)) (z : UnitAddCircle) :
    (circleCharacterSynthesis r z).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  change star ((∑ n ∈ r.support, r n • fourier n) z) =
    (∑ n ∈ r.support, r n • fourier n) z
  simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
    star_sum, star_mul]
  have hs (n : ℤ) (hn : n ∈ r.support) : -n ∈ r.support := by
    rw [Finsupp.mem_support_iff, hr]
    exact star_ne_zero.mpr (Finsupp.mem_support_iff.mp hn)
  apply Finset.sum_bij (fun n _ => -n) hs
    (fun a _ b _ h => neg_injective h)
    (fun n hn => ⟨-n, hs n hn, neg_neg n⟩)
  intro n hn
  rw [hr]
  have hf : star (fourier n z) = fourier (-n) z := fourier_neg.symm
  rw [hf, mul_comm]

theorem dividedCorrectionCoefficients_norm_le (γ : ℤ →₀ ℝ) (β : ℤ →₀ ℂ)
    (hβ : β 0 = 0) (hd : ∀ n : ℤ, n ≠ 0 → 1/2 < cyclicCorrectionDenominator γ n)
    (n : ℤ) : ‖dividedCorrectionCoefficients γ β n‖ ≤ 2 * ‖β n‖ := by
  by_cases hn : n = 0
  · simp [dividedCorrectionCoefficients_apply, hn, hβ]
  · have hp : 0 < cyclicCorrectionDenominator γ n := lt_trans (by norm_num) (hd n hn)
    rw [dividedCorrectionCoefficients_apply, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hp]
    apply (div_le_iff₀ hp).mpr
    have hnorm := norm_nonneg (β n)
    nlinarith [hd n hn]

noncomputable def circleCoefficientMass (r : ℤ →₀ ℂ) : ℝ := ∑ n ∈ r.support, ‖r n‖

theorem dividedCorrectionCoefficients_mass_le (γ : ℤ →₀ ℝ) (β : ℤ →₀ ℂ)
    (hβ : β 0 = 0) (hd : ∀ n : ℤ, n ≠ 0 → 1/2 < cyclicCorrectionDenominator γ n) :
    circleCoefficientMass (dividedCorrectionCoefficients γ β) ≤ 2 * circleCoefficientMass β := by
  have hd0 (n : ℤ) (hn : n ≠ 0) : cyclicCorrectionDenominator γ n ≠ 0 :=
    ne_of_gt (lt_trans (by norm_num) (hd n hn))
  unfold circleCoefficientMass
  rw [dividedCorrectionCoefficients_support γ β hβ hd0, Finset.mul_sum]
  exact Finset.sum_le_sum (fun n _ => dividedCorrectionCoefficients_norm_le γ β hβ hd n)

theorem exists_real_exact_weighted_correction (γ : ℤ →₀ ℝ) (θ : ℝ) (hθ : θ < 1/4)
    (h0 : |γ 0 - 1| ≤ θ) (hs : ∀ n : ℤ, n ≠ 0 → |γ n| ≤ θ)
    (q : torusCharacterAlgebra) (hq : ∀ z, (q.val z).im = 0)
    (ha : ∀ z, q.val z.swap = -q.val z) (p : C(UnitAddCircle, ℂ))
    (β : ℤ →₀ ℂ) (hβ0 : β 0 = 0) (hβ : ∀ n, β (-n) = star (β n))
    (he : circleCharacterSynthesis β = p - weightedCharacterMarginal γ q) :
    ∃ (r : ℤ →₀ ℂ) (qhat : torusCharacterAlgebra),
      qhat = q + finiteMarginalCorrection r ∧
      (∀ z, (qhat.val z).im = 0) ∧ (∀ z, qhat.val z.swap = -qhat.val z) ∧
      weightedCharacterMarginal γ qhat = p ∧
      circleCoefficientMass r ≤ 2 * circleCoefficientMass β := by
  let r := dividedCorrectionCoefficients γ β
  have hd (n : ℤ) (hn : n ≠ 0) : 1/2 < cyclicCorrectionDenominator γ n :=
    cyclicCorrectionDenominator_gt_half γ θ hθ h0 hs n hn
  have hd0 (n : ℤ) (hn : n ≠ 0) : cyclicCorrectionDenominator γ n ≠ 0 :=
    ne_of_gt (lt_trans (by norm_num) (hd n hn))
  have hr (z : UnitAddCircle) : (circleCharacterSynthesis r z).im = 0 :=
    circleCharacterSynthesis_real r (dividedCorrectionCoefficients_conjugate γ β hβ) z
  refine ⟨r, q + finiteMarginalCorrection r, rfl, ?_, ?_, ?_,
    dividedCorrectionCoefficients_mass_le γ β hβ0 hd⟩
  · intro z
    change (q.val z + (finiteMarginalCorrection r).val z).im = 0
    rw [Complex.add_im, hq, finiteMarginalCorrection_real r hr, add_zero]
  · intro z
    change q.val z.swap + (finiteMarginalCorrection r).val z.swap =
      -(q.val z + (finiteMarginalCorrection r).val z)
    rw [ha, finiteMarginalCorrection_antisymmetric]
    ring
  · exact weightedMarginal_exact_finite_correction γ q p β hβ0 he hd0

end CStarAbsorption
