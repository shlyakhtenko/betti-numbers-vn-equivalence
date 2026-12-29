import CStarAbsorption.CenteredErrorCoefficients
import CStarAbsorption.RealFiniteVector

/-! # Cyclic coefficient bounds from the concrete cocycle Hilbert norm -/
namespace CStarAbsorption

open Complementation

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

theorem realFiniteVector_coordinate_bound {G : Type*} (x : G →₀ ℝ) (g : G) :
    |x g| ≤ ‖realFiniteVector G x‖ := by
  simpa only [realFiniteVector_apply, Complex.norm_real, Real.norm_eq_abs] using
    groupCoefficient_norm_le g (realFiniteVector G x)

theorem realFiniteVector_delta_distance {G : Type*} [Group G] (x : G →₀ ℝ) :
    ‖realFiniteVector G (x - Finsupp.single 1 1)‖ =
      ‖realFiniteVector G x - groupDelta 1‖ := by
  rw [map_sub, realFiniteVector_single, one_smul]

theorem cyclicCoefficientRestriction_zero_bound {G : Type*} [Group G]
    (w : G) (hw : orderOf w = 0) (x : G →₀ ℝ) (θ : ℝ)
    (hθ : ‖realFiniteVector G x - groupDelta 1‖ ≤ θ) :
    |cyclicCoefficientRestriction w hw x 0 - 1| ≤ θ := by
  have h := realFiniteVector_coordinate_bound (x - Finsupp.single 1 1) (1 : G)
  rw [realFiniteVector_delta_distance] at h
  simp only [cyclicCoefficientRestriction_apply, zpow_zero]
  have hc : |x 1 - 1| ≤ ‖realFiniteVector G x - groupDelta 1‖ := by
    simpa only [Finsupp.sub_apply, Finsupp.single_eq_same] using h
  exact hc.trans hθ

theorem cyclicCoefficientRestriction_nonzero_bound {G : Type*} [Group G]
    (w : G) (hw : orderOf w = 0) (x : G →₀ ℝ) (θ : ℝ)
    (hθ : ‖realFiniteVector G x - groupDelta 1‖ ≤ θ) (n : ℤ) (hn : n ≠ 0) :
    |cyclicCoefficientRestriction w hw x n| ≤ θ := by
  have hp : w^n ≠ 1 := fun h => hn ((infiniteOrder_zpow_eq_one w hw n).mp h)
  have h := realFiniteVector_coordinate_bound (x - Finsupp.single 1 1) (w^n)
  rw [realFiniteVector_delta_distance] at h
  simp only [cyclicCoefficientRestriction_apply]
  have hc : |x (w^n)| ≤ ‖realFiniteVector G x - groupDelta 1‖ := by
    simpa [Finsupp.sub_apply, Finsupp.single_apply, hp, Ne.symm hp] using h
  exact hc.trans hθ

noncomputable def cyclicMarginalErrorWeight (γ : ℤ →₀ ℝ) (n : ℤ) : ℝ :=
  (if n = 0 then 2 else 0) - (γ n + γ (-n))

theorem cyclicMarginalErrorWeight_bound (γ : ℤ →₀ ℝ) (θ : ℝ)
    (h0 : |γ 0 - 1| ≤ θ) (hs : ∀ n : ℤ, n ≠ 0 → |γ n| ≤ θ) (n : ℤ) :
    |cyclicMarginalErrorWeight γ n| ≤ 2*θ := by
  by_cases hn : n = 0
  · subst n
    simp only [cyclicMarginalErrorWeight, if_true, neg_zero]
    have h := abs_le.mp h0
    apply abs_le.mpr
    constructor <;> linarith
  · simp only [cyclicMarginalErrorWeight, if_neg hn, zero_sub, abs_neg]
    have hp := abs_le.mp (hs n hn)
    have hm := abs_le.mp (hs (-n) (neg_ne_zero.mpr hn))
    apply abs_le.mpr
    constructor <;> linarith

theorem exists_corrected_coboundary_conjugate_of_norm {ι : Type*}
    [DecidableEq (FreeGroup ι)] (i : ι) (x : FreeGroup ι →₀ ℝ)
    (w : FreeGroup ι) (hw : orderOf w = 0) (θ : ℝ) (hθ : θ < 1/4)
    (hnorm : ‖realFiniteVector (FreeGroup ι)
      (finiteSupportFreeCocycle (finiteCoboundaryGeneratorData i x) w) - groupDelta 1‖ ≤ θ)
    (q : torusCharacterAlgebra) (hq : ∀ z, (q.val z).im = 0)
    (ha : ∀ z, q.val z.swap = -q.val z) :
    ∃ (qhat : torusCharacterAlgebra) (K : CoarseTensor (reducedPolynomialCore (FreeGroup ι))),
      (∀ z, (qhat.val z).im = 0) ∧ (∀ z, qhat.val z.swap = -qhat.val z) ∧
      coarseTensorMap (reducedPolynomialCore (FreeGroup ι)).subtype.toLinearMap K =
        characterTensorEvaluation w (ambientLaurentKernel qhat) ∧
      coarseDagger _ K = -K ∧
      coarseDerivationIsReal _ (finiteCoboundaryKernelDerivation i x K) ∧
      IsCoarseConjugateVariable _ (polynomialCoreTrace (FreeGroup ι))
        (finiteCoboundaryKernelDerivation i x K) (polynomialKernelMarginal w q) :=
  exists_corrected_coboundary_conjugate i x w hw θ hθ
    (cyclicCoefficientRestriction_zero_bound w hw _ θ hnorm)
    (cyclicCoefficientRestriction_nonzero_bound w hw _ θ hnorm) q hq ha

theorem circleCoefficientMass_eq_sum (r : ℤ →₀ ℂ) (s : Finset ℤ)
    (hs : r.support ⊆ s) : circleCoefficientMass r = ∑ n ∈ s, ‖r n‖ := by
  apply Finset.sum_subset hs
  intro n hn hnr
  rw [Finsupp.notMem_support_iff.mp hnr, norm_zero]

theorem circleCoefficientMass_add_le (r t : ℤ →₀ ℂ) :
    circleCoefficientMass (r+t) ≤ circleCoefficientMass r + circleCoefficientMass t := by
  rw [circleCoefficientMass_eq_sum (r+t) (r.support ∪ t.support) Finsupp.support_add,
    circleCoefficientMass_eq_sum r (r.support ∪ t.support) Finset.subset_union_left,
    circleCoefficientMass_eq_sum t (r.support ∪ t.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun n _ => norm_add_le (r n) (t n))

theorem circleCoefficientMass_single (n : ℤ) (a : ℂ) :
    circleCoefficientMass (Finsupp.single n a) = ‖a‖ := by
  change (Finsupp.single n a).sum (fun _ z => ‖z‖) = ‖a‖
  exact Finsupp.sum_single_index (norm_zero : ‖(0 : ℂ)‖ = 0)

theorem circleCoefficientMass_sum_le {I : Type*} (s : Finset I) (r : I → ℤ →₀ ℂ) :
    circleCoefficientMass (∑ i ∈ s, r i) ≤ ∑ i ∈ s, circleCoefficientMass (r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [circleCoefficientMass]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (circleCoefficientMass_add_le _ _).trans (add_le_add (le_refl _) ih)

noncomputable def marginalErrorCoefficients (γ : ℤ →₀ ℝ) (c : (ℤ × ℤ) →₀ ℂ) : ℤ →₀ ℂ :=
  ∑ p ∈ c.support, Finsupp.single (p.1+p.2) (c p * (cyclicMarginalErrorWeight γ p.2 : ℂ))

theorem marginalErrorCoefficients_mass_bound (γ : ℤ →₀ ℝ) (θ : ℝ)
    (h0 : |γ 0 - 1| ≤ θ) (hs : ∀ n : ℤ, n ≠ 0 → |γ n| ≤ θ)
    (c : (ℤ × ℤ) →₀ ℂ) :
    circleCoefficientMass (marginalErrorCoefficients γ c) ≤
      2*θ * ∑ p ∈ c.support, ‖c p‖ := by
  unfold marginalErrorCoefficients
  apply (circleCoefficientMass_sum_le c.support _).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  rw [circleCoefficientMass_single, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (cyclicMarginalErrorWeight_bound γ θ h0 hs p.2)
    (norm_nonneg (c p))).trans_eq (mul_comm _ _)

noncomputable def marginalErrorLinear (γ : ℤ →₀ ℝ) :
    torusCharacterAlgebra →ₗ[ℂ] C(UnitAddCircle, ℂ) :=
  characterMarginalLinear.comp torusCharacterAlgebra.subtype.toLinearMap -
    kernelMarginalLinear (cyclicRealWeight γ)

theorem marginalErrorLinear_character (γ : ℤ →₀ ℝ) (j k : ℤ) :
    marginalErrorLinear γ (bundledTorusCharacter (j,k)) =
      (cyclicMarginalErrorWeight γ k : ℂ) • fourier (j+k) := by
  change characterMarginal (torusCharacter (j,k)) -
    weightedCharacterMarginal γ (bundledTorusCharacter (j,k)) = _
  rw [characterMarginal_character_explicit, weightedCharacterMarginal_character]
  ext z
  by_cases hk : k = 0
  · simp only [hk, if_true, neg_zero, add_zero, ContinuousMap.sub_apply,
      ContinuousMap.smul_apply, smul_eq_mul, cyclicMarginalErrorWeight,
      Complex.ofReal_sub, Complex.ofReal_ofNat, Complex.ofReal_add]
    ring
  · simp only [hk, if_false, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
      ContinuousMap.zero_apply, smul_eq_mul, cyclicMarginalErrorWeight,
      Complex.ofReal_sub, Complex.ofReal_zero, Complex.ofReal_add]
    ring

theorem circleCharacterSynthesis_single (n : ℤ) (a : ℂ) :
    circleCharacterSynthesis (Finsupp.single n a) = a • fourier n :=
  Finsupp.linearCombination_single ℂ a n

theorem marginalErrorCoefficients_synthesis (γ : ℤ →₀ ℝ) (c : (ℤ × ℤ) →₀ ℂ) :
    circleCharacterSynthesis (marginalErrorCoefficients γ c) =
      marginalErrorLinear γ (bundledCharacterSynthesis c) := by
  change circleCharacterSynthesis
    (∑ p ∈ c.support, Finsupp.single (p.1+p.2) (c p * (cyclicMarginalErrorWeight γ p.2 : ℂ))) =
      marginalErrorLinear γ (∑ p ∈ c.support, c p • bundledTorusCharacter p)
  simp only [map_sum, map_smul, circleCharacterSynthesis_single]
  apply Finset.sum_congr rfl
  intro p hp
  rw [show p = (p.1,p.2) from rfl, marginalErrorLinear_character]
  ext z
  simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc]

theorem weightedMarginal_error_mass_bound (γ : ℤ →₀ ℝ) (θ : ℝ)
    (h0 : |γ 0 - 1| ≤ θ) (hs : ∀ n : ℤ, n ≠ 0 → |γ n| ≤ θ)
    (q : torusCharacterAlgebra) (c : (ℤ × ℤ) →₀ ℂ) (hc : bundledCharacterSynthesis c = q)
    (β : ℤ →₀ ℂ)
    (hβ : circleCharacterSynthesis β = characterMarginal q.val - weightedCharacterMarginal γ q) :
    circleCoefficientMass β ≤ 2*θ * ∑ p ∈ c.support, ‖c p‖ := by
  have he : β = marginalErrorCoefficients γ c := by
    apply circleCharacterSynthesis_injective
    exact hβ.trans ((congrArg (marginalErrorLinear γ) hc).symm.trans
      (marginalErrorCoefficients_synthesis γ c).symm)
  rw [he]
  exact marginalErrorCoefficients_mass_bound γ θ h0 hs c

theorem exists_weighted_correction_mass_bound (γ : ℤ →₀ ℝ) (θ : ℝ)
    (hθ : θ < 1/4) (h0 : |γ 0 - 1| ≤ θ) (hs : ∀ n : ℤ, n ≠ 0 → |γ n| ≤ θ)
    (q : torusCharacterAlgebra) (hq : ∀ z, (q.val z).im = 0)
    (ha : ∀ z, q.val z.swap = -q.val z)
    (c : (ℤ × ℤ) →₀ ℂ) (hc : bundledCharacterSynthesis c = q) :
    ∃ (r : ℤ →₀ ℂ) (qhat : torusCharacterAlgebra),
      qhat = q + finiteMarginalCorrection r ∧
      (∀ z, (qhat.val z).im = 0) ∧ (∀ z, qhat.val z.swap = -qhat.val z) ∧
      weightedCharacterMarginal γ qhat = characterMarginal q.val ∧
      circleCoefficientMass r ≤ 4*θ * ∑ p ∈ c.support, ‖c p‖ := by
  obtain ⟨β, r, qhat, he, _, _, heq, hreal, hanti, hexact, hmass⟩ :=
    exists_weighted_correction_to_original_marginal γ θ hθ h0 hs q hq ha
  refine ⟨r, qhat, heq, hreal, hanti, hexact, ?_⟩
  have hb := weightedMarginal_error_mass_bound γ θ h0 hs q c hc β he
  linarith

end CStarAbsorption
