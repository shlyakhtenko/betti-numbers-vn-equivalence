import CStarAbsorption.FiniteMarginalCorrection

/-! # Centered real finite Fourier coefficients for marginal errors -/
namespace CStarAbsorption

open MeasureTheory

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

theorem circleCoefficient_integrable (n : ℤ) (f : C(UnitAddCircle, ℂ)) :
    Integrable (fun z => fourier (-n) z * f z) :=
  continuous_circle_complex_integrable _ ((fourier (-n)).continuous.mul f.continuous)

noncomputable def circleCoefficient (n : ℤ) : C(UnitAddCircle, ℂ) →ₗ[ℂ] ℂ where
  toFun f := ∫ z, fourier (-n) z * f z
  map_add' f g := by
    simp only [ContinuousMap.add_apply, mul_add]
    exact integral_add (circleCoefficient_integrable n f) (circleCoefficient_integrable n g)
  map_smul' a f := by
    simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [mul_left_comm (fourier (-n) _) a]
    exact integral_const_mul _ _

theorem circleCoefficient_character (n j : ℤ) :
    circleCoefficient n (fourier j) = if n = j then 1 else 0 := by
  change (∫ z : UnitAddCircle, fourier (-n) z * fourier j z) = _
  simp_rw [← fourier_add]
  rw [unitCircle_fourier_integral]
  have h : -n+j = 0 ↔ n = j := by omega
  simp only [h]

theorem circleCoefficient_synthesis (r : ℤ →₀ ℂ) (n : ℤ) :
    circleCoefficient n (circleCharacterSynthesis r) = r n := by
  change circleCoefficient n (∑ j ∈ r.support, r j • fourier j) = _
  simp only [map_sum, map_smul, circleCoefficient_character, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  by_cases h : n ∈ r.support
  · simp [h]
  · simp [h, Finsupp.notMem_support_iff.mp h]

theorem circleCoefficient_zero (f : C(UnitAddCircle, ℂ)) :
    circleCoefficient 0 f = ∫ z, f z := by
  change (∫ z : UnitAddCircle, fourier (-0) z * f z) = _
  simp

theorem circleCoefficient_real_symmetry (f : C(UnitAddCircle, ℂ))
    (hf : ∀ z, (f z).im = 0) (n : ℤ) :
    circleCoefficient (-n) f = star (circleCoefficient n f) := by
  change (∫ z : UnitAddCircle, fourier (-(-n)) z * f z) =
    star (∫ z : UnitAddCircle, fourier (-n) z * f z)
  rw [Complex.star_def, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with z
  simp only [neg_neg, map_mul, ← fourier_neg, Complex.conj_eq_iff_im.mpr (hf z)]

theorem circleCharacterSynthesis_polynomial_surjective (f : C(UnitAddCircle, ℂ))
    (hf : f ∈ fourierSubalgebra (T := 1)) :
    ∃ r : ℤ →₀ ℂ, circleCharacterSynthesis r = f := by
  have hm : f ∈ (fourierSubalgebra (T := 1)).toSubalgebra.toSubmodule := hf
  rw [fourierSubalgebra_coe] at hm
  obtain ⟨r, hr⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hm
  exact ⟨r, hr⟩

theorem exists_centered_real_circle_coefficients (f : C(UnitAddCircle, ℂ))
    (hp : f ∈ fourierSubalgebra (T := 1)) (hr : ∀ z, (f z).im = 0)
    (h0 : ∫ z, f z = 0) :
    ∃ r : ℤ →₀ ℂ, circleCharacterSynthesis r = f ∧ r 0 = 0 ∧
      ∀ n, r (-n) = star (r n) := by
  obtain ⟨r, he⟩ := circleCharacterSynthesis_polynomial_surjective f hp
  have hc (n : ℤ) : r n = circleCoefficient n f :=
    (circleCoefficient_synthesis r n).symm.trans (congrArg (circleCoefficient n) he)
  refine ⟨r, he, (hc 0).trans ((circleCoefficient_zero f).trans h0), ?_⟩
  intro n
  exact (hc (-n)).trans ((circleCoefficient_real_symmetry f hr n).trans
    (congrArg star (hc n).symm))

noncomputable def marginalConstantCoefficient : torusCharacterAlgebra →ₗ[ℂ] ℂ :=
  (circleCoefficient 0).comp
    (characterMarginalLinear.comp torusCharacterAlgebra.subtype.toLinearMap)

theorem marginalConstantCoefficient_character (j k : ℤ) :
    marginalConstantCoefficient (bundledTorusCharacter (j,k)) =
      if j = 0 ∧ k = 0 then 2 else 0 := by
  change circleCoefficient 0 (characterMarginal (torusCharacter (j,k))) = _
  rw [characterMarginal_character_explicit]
  by_cases hk : k = 0
  · simp only [hk, if_true, map_smul, circleCoefficient_character, smul_eq_mul]
    by_cases hj : j = 0 <;> simp [hj, eq_comm]
  · simp [hk]

theorem marginalConstantCoefficient_swap (q : torusCharacterAlgebra) :
    marginalConstantCoefficient (bundledTorusSwap q) = marginalConstantCoefficient q := by
  induction q using torusCharacterAlgebra_induction with
  | hchar p =>
    rcases p with ⟨j,k⟩
    simp only [bundledTorusSwap_character, Prod.swap_prod_mk,
      marginalConstantCoefficient_character, and_comm]
  | hzero => simp only [map_zero]
  | hadd p q hp hq => simp only [map_add, hp, hq]
  | hsmul a q hq => simp only [map_smul, hq]

theorem characterMarginal_centered (q : torusCharacterAlgebra)
    (ha : ∀ z, q.val z.swap = -q.val z) : ∫ z, characterMarginal q.val z = 0 := by
  have h := marginalConstantCoefficient_swap q
  rw [bundledTorusSwap_antisymmetric q ha, map_neg marginalConstantCoefficient q] at h
  have hz := CharZero.neg_eq_self_iff.mp h
  exact (circleCoefficient_zero (characterMarginal q.val)).symm.trans hz

theorem weightedCharacterMarginal_centered (γ : ℤ →₀ ℝ) (q : torusCharacterAlgebra)
    (ha : ∀ z, q.val z.swap = -q.val z) : ∫ z, weightedCharacterMarginal γ q z = 0 :=
  characterMarginal_centered (weightedCharacterKernel γ q)
    (weightedCharacterKernel_antisymmetric γ q ha)

theorem circleCharacterSynthesis_injective : Function.Injective circleCharacterSynthesis := by
  intro r s h
  ext n
  exact (circleCoefficient_synthesis r n).symm.trans
    ((congrArg (circleCoefficient n) h).trans (circleCoefficient_synthesis s n))

theorem exists_weighted_marginal_error_coefficients (γ : ℤ →₀ ℝ)
    (q : torusCharacterAlgebra) (hq : ∀ z, (q.val z).im = 0)
    (ha : ∀ z, q.val z.swap = -q.val z) (p : C(UnitAddCircle, ℂ))
    (hp : p ∈ fourierSubalgebra (T := 1)) (hr : ∀ z, (p z).im = 0)
    (h0 : ∫ z, p z = 0) :
    ∃ β : ℤ →₀ ℂ, circleCharacterSynthesis β = p - weightedCharacterMarginal γ q ∧
      β 0 = 0 ∧ ∀ n, β (-n) = star (β n) := by
  apply exists_centered_real_circle_coefficients
    (p - weightedCharacterMarginal γ q)
    ((fourierSubalgebra (T := 1)).sub_mem hp (weightedCharacterMarginal_polynomial γ q))
  · intro z
    change (p z - weightedCharacterMarginal γ q z).im = 0
    rw [Complex.sub_im, hr, weightedCharacterMarginal_real γ q hq, sub_self]
  · change (∫ z, p z - weightedCharacterMarginal γ q z) = 0
    rw [integral_sub (continuous_circle_complex_integrable p p.continuous)
      (continuous_circle_complex_integrable _ (weightedCharacterMarginal γ q).continuous),
      h0, weightedCharacterMarginal_centered γ q ha, sub_self]

theorem exists_polynomial_exact_weighted_correction (γ : ℤ →₀ ℝ) (θ : ℝ) (hθ : θ < 1/4)
    (h0 : |γ 0 - 1| ≤ θ) (hs : ∀ n : ℤ, n ≠ 0 → |γ n| ≤ θ)
    (q : torusCharacterAlgebra) (hq : ∀ z, (q.val z).im = 0)
    (ha : ∀ z, q.val z.swap = -q.val z) (p : C(UnitAddCircle, ℂ))
    (hp : p ∈ fourierSubalgebra (T := 1)) (hr : ∀ z, (p z).im = 0)
    (hc : ∫ z, p z = 0) :
    ∃ (β r : ℤ →₀ ℂ) (qhat : torusCharacterAlgebra),
      circleCharacterSynthesis β = p - weightedCharacterMarginal γ q ∧
      β 0 = 0 ∧ (∀ n, β (-n) = star (β n)) ∧
      qhat = q + finiteMarginalCorrection r ∧
      (∀ z, (qhat.val z).im = 0) ∧ (∀ z, qhat.val z.swap = -qhat.val z) ∧
      weightedCharacterMarginal γ qhat = p ∧
      circleCoefficientMass r ≤ 2 * circleCoefficientMass β := by
  obtain ⟨β, he, hβ0, hβ⟩ := exists_weighted_marginal_error_coefficients γ q hq ha p hp hr hc
  obtain ⟨r, qhat, heq, hreal, hanti, hexact, hmass⟩ :=
    exists_real_exact_weighted_correction γ θ hθ h0 hs q hq ha p β hβ0 hβ he
  exact ⟨β, r, qhat, he, hβ0, hβ, heq, hreal, hanti, hexact, hmass⟩

theorem exists_weighted_correction_to_original_marginal (γ : ℤ →₀ ℝ) (θ : ℝ)
    (hθ : θ < 1/4) (h0 : |γ 0 - 1| ≤ θ) (hs : ∀ n : ℤ, n ≠ 0 → |γ n| ≤ θ)
    (q : torusCharacterAlgebra) (hq : ∀ z, (q.val z).im = 0)
    (ha : ∀ z, q.val z.swap = -q.val z) :
    ∃ (β r : ℤ →₀ ℂ) (qhat : torusCharacterAlgebra),
      circleCharacterSynthesis β = characterMarginal q.val - weightedCharacterMarginal γ q ∧
      β 0 = 0 ∧ (∀ n, β (-n) = star (β n)) ∧
      qhat = q + finiteMarginalCorrection r ∧
      (∀ z, (qhat.val z).im = 0) ∧ (∀ z, qhat.val z.swap = -qhat.val z) ∧
      weightedCharacterMarginal γ qhat = characterMarginal q.val ∧
      circleCoefficientMass r ≤ 2 * circleCoefficientMass β :=
  exists_polynomial_exact_weighted_correction γ θ hθ h0 hs q hq ha
    (characterMarginal q.val) (characterMarginal_mem q.property)
    (characterMarginal_real q.val hq) (characterMarginal_centered q ha)

theorem exists_corrected_cocycle_conjugate {ι : Type*} [DecidableEq (FreeGroup ι)]
    (v : ι → FreeGroup ι →₀ ℝ) (w : FreeGroup ι) (hw : orderOf w = 0)
    (θ : ℝ) (hθ : θ < 1/4)
    (h0 : |cyclicCoefficientRestriction w hw (finiteSupportFreeCocycle v w) 0 - 1| ≤ θ)
    (hs : ∀ n : ℤ, n ≠ 0 →
      |cyclicCoefficientRestriction w hw (finiteSupportFreeCocycle v w) n| ≤ θ)
    (q : torusCharacterAlgebra) (hq : ∀ z, (q.val z).im = 0)
    (ha : ∀ z, q.val z.swap = -q.val z) :
    ∃ (qhat : torusCharacterAlgebra) (K : CoarseTensor (reducedPolynomialCore (FreeGroup ι))),
      (∀ z, (qhat.val z).im = 0) ∧ (∀ z, qhat.val z.swap = -qhat.val z) ∧
      coarseTensorMap (reducedPolynomialCore (FreeGroup ι)).subtype.toLinearMap K =
        characterTensorEvaluation w (ambientLaurentKernel qhat) ∧
      coarseDagger _ K = -K ∧
      IsCoarseConjugateVariable _ (polynomialCoreTrace (FreeGroup ι))
        (coarseDerivationRightMul _ (finiteCocycleCoreDerivation v) K)
        (polynomialKernelMarginal w q) := by
  let γ := cyclicCoefficientRestriction w hw (finiteSupportFreeCocycle v w)
  let hc := exists_weighted_correction_to_original_marginal γ θ hθ h0 hs q hq ha
  let hr := Classical.choose_spec hc
  let hqhat := Classical.choose_spec hr
  let qhat := Classical.choose hqhat
  have hprops := Classical.choose_spec hqhat
  have hreal := hprops.2.2.2.2.1
  have hanti := hprops.2.2.2.2.2.1
  have hexact := hprops.2.2.2.2.2.2.1
  let hlift := ambientLaurentKernel_core_lift w hw qhat hreal hanti
  let K := Classical.choose hlift
  have hK := Classical.choose_spec hlift
  have he : polynomialKernelMarginal w (weightedCharacterKernel γ qhat) =
      polynomialKernelMarginal w q := by
    apply Subtype.val_injective
    exact congrArg (groupCircleCalculus w) hexact
  refine ⟨qhat, K, hreal, hanti, hK.1, hK.2, ?_⟩
  rw [← he]
  exact finiteCocycle_weighted_conjugate v w hw qhat hreal hanti K hK.1

theorem exists_corrected_coboundary_conjugate {ι : Type*} [DecidableEq (FreeGroup ι)]
    (i : ι) (x : FreeGroup ι →₀ ℝ) (w : FreeGroup ι) (hw : orderOf w = 0)
    (θ : ℝ) (hθ : θ < 1/4)
    (h0 : |cyclicCoefficientRestriction w hw
      (finiteSupportFreeCocycle (finiteCoboundaryGeneratorData i x) w) 0 - 1| ≤ θ)
    (hs : ∀ n : ℤ, n ≠ 0 → |cyclicCoefficientRestriction w hw
      (finiteSupportFreeCocycle (finiteCoboundaryGeneratorData i x) w) n| ≤ θ)
    (q : torusCharacterAlgebra) (hq : ∀ z, (q.val z).im = 0)
    (ha : ∀ z, q.val z.swap = -q.val z) :
    ∃ (qhat : torusCharacterAlgebra) (K : CoarseTensor (reducedPolynomialCore (FreeGroup ι))),
      (∀ z, (qhat.val z).im = 0) ∧ (∀ z, qhat.val z.swap = -qhat.val z) ∧
      coarseTensorMap (reducedPolynomialCore (FreeGroup ι)).subtype.toLinearMap K =
        characterTensorEvaluation w (ambientLaurentKernel qhat) ∧
      coarseDagger _ K = -K ∧
      coarseDerivationIsReal _ (finiteCoboundaryKernelDerivation i x K) ∧
      IsCoarseConjugateVariable _ (polynomialCoreTrace (FreeGroup ι))
        (finiteCoboundaryKernelDerivation i x K) (polynomialKernelMarginal w q) := by
  let hc := exists_corrected_cocycle_conjugate (finiteCoboundaryGeneratorData i x)
    w hw θ hθ h0 hs q hq ha
  let qhat := Classical.choose hc
  let hqhat := Classical.choose_spec hc
  let K := Classical.choose hqhat
  have hK := Classical.choose_spec hqhat
  exact ⟨qhat, K, hK.1, hK.2.1, hK.2.2.1, hK.2.2.2.1,
    finiteCoboundaryKernelDerivation_real i x K hK.2.2.2.1, hK.2.2.2.2⟩

end CStarAbsorption
