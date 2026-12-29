import CStarAbsorption.CyclicCoefficientBounds

/-! # Coefficient bounds for the corrected torus and Laurent kernels -/
namespace CStarAbsorption

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

noncomputable def torusCoefficientMass (c : (ℤ × ℤ) →₀ ℂ) : ℝ :=
  ∑ p ∈ c.support, ‖c p‖

theorem torusCoefficientMass_nonneg (c : (ℤ × ℤ) →₀ ℂ) : 0 ≤ torusCoefficientMass c :=
  Finset.sum_nonneg (fun _ _ => norm_nonneg _)

theorem torusCoefficientMass_eq_sum (c : (ℤ × ℤ) →₀ ℂ) (s : Finset (ℤ × ℤ))
    (hs : c.support ⊆ s) : torusCoefficientMass c = ∑ p ∈ s, ‖c p‖ := by
  apply Finset.sum_subset hs
  intro p hp hpc
  rw [Finsupp.notMem_support_iff.mp hpc, norm_zero]

theorem torusCoefficientMass_add_le (c d : (ℤ × ℤ) →₀ ℂ) :
    torusCoefficientMass (c+d) ≤ torusCoefficientMass c + torusCoefficientMass d := by
  rw [torusCoefficientMass_eq_sum (c+d) (c.support ∪ d.support) Finsupp.support_add,
    torusCoefficientMass_eq_sum c (c.support ∪ d.support) Finset.subset_union_left,
    torusCoefficientMass_eq_sum d (c.support ∪ d.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun p _ => norm_add_le (c p) (d p))

theorem torusCoefficientMass_neg (c : (ℤ × ℤ) →₀ ℂ) :
    torusCoefficientMass (-c) = torusCoefficientMass c := by
  simp only [torusCoefficientMass, Finsupp.support_neg, Finsupp.neg_apply, norm_neg]

theorem torusCoefficientMass_sub_le (c d : (ℤ × ℤ) →₀ ℂ) :
    torusCoefficientMass (c-d) ≤ torusCoefficientMass c + torusCoefficientMass d := by
  simpa only [sub_eq_add_neg, torusCoefficientMass_neg] using torusCoefficientMass_add_le c (-d)

theorem torusCoefficientMass_single (p : ℤ × ℤ) (a : ℂ) :
    torusCoefficientMass (Finsupp.single p a) = ‖a‖ := by
  change (Finsupp.single p a).sum (fun _ z => ‖z‖) = ‖a‖
  exact Finsupp.sum_single_index (norm_zero : ‖(0 : ℂ)‖ = 0)

theorem torusCoefficientMass_sum_le {I : Type*} (s : Finset I)
    (c : I → (ℤ × ℤ) →₀ ℂ) :
    torusCoefficientMass (∑ i ∈ s, c i) ≤ ∑ i ∈ s, torusCoefficientMass (c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [torusCoefficientMass]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (torusCoefficientMass_add_le _ _).trans (add_le_add (le_refl _) ih)

noncomputable def torusCorrectionCoefficients (r : ℤ →₀ ℂ) : (ℤ × ℤ) →₀ ℂ :=
  ∑ n ∈ r.support, (Finsupp.single (n,0) (r n / 2) - Finsupp.single (0,n) (r n / 2))

theorem torusCorrectionCoefficients_mass_le (r : ℤ →₀ ℂ) :
    torusCoefficientMass (torusCorrectionCoefficients r) ≤ circleCoefficientMass r := by
  apply (torusCoefficientMass_sum_le r.support _).trans
  apply Finset.sum_le_sum
  intro n hn
  apply (torusCoefficientMass_sub_le _ _).trans
  rw [torusCoefficientMass_single, torusCoefficientMass_single, norm_div]
  norm_num

noncomputable def laurentKernelCoefficients (c : (ℤ × ℤ) →₀ ℂ) : (ℤ × ℤ) →₀ ℂ :=
  ∑ p ∈ c.support,
    (Finsupp.single (p.1+1,p.2-1) (c p) - Finsupp.single p (c p))

theorem laurentKernelCoefficients_mass_le (c : (ℤ × ℤ) →₀ ℂ) :
    torusCoefficientMass (laurentKernelCoefficients c) ≤ 2 * torusCoefficientMass c := by
  apply (torusCoefficientMass_sum_le c.support _).trans
  change (∑ p ∈ c.support, torusCoefficientMass
    (Finsupp.single (p.1+1,p.2-1) (c p) - Finsupp.single p (c p))) ≤
      2 * ∑ p ∈ c.support, ‖c p‖
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  exact (torusCoefficientMass_sub_le _ _).trans_eq (by
    rw [torusCoefficientMass_single, torusCoefficientMass_single, two_mul])

theorem bundledCharacterSynthesis_single (p : ℤ × ℤ) (a : ℂ) :
    bundledCharacterSynthesis (Finsupp.single p a) = a • bundledTorusCharacter p :=
  Finsupp.linearCombination_single ℂ a p

theorem torusCorrectionCoefficients_synthesis (r : ℤ →₀ ℂ) :
    bundledCharacterSynthesis (torusCorrectionCoefficients r) = finiteMarginalCorrection r := by
  change bundledCharacterSynthesis
    (∑ n ∈ r.support, (Finsupp.single (n,0) (r n / 2) - Finsupp.single (0,n) (r n / 2))) =
      ∑ n ∈ r.support, r n • marginalCorrectionCharacter n
  simp only [map_sum, map_sub, bundledCharacterSynthesis_single]
  apply Finset.sum_congr rfl
  intro n hn
  apply Subtype.ext
  ext z
  change (r n / 2) * torusCharacter (n,0) z - (r n / 2) * torusCharacter (0,n) z =
    r n * ((1/2 : ℂ) * (torusCharacter (n,0) z - torusCharacter (0,n) z))
  ring

theorem laurentKernelCoefficients_synthesis (c : (ℤ × ℤ) →₀ ℂ) :
    bundledCharacterSynthesis (laurentKernelCoefficients c) =
      ambientLaurentKernel (bundledCharacterSynthesis c) := by
  change bundledCharacterSynthesis (∑ p ∈ c.support,
    (Finsupp.single (p.1+1,p.2-1) (c p) - Finsupp.single p (c p))) =
      ambientLaurentKernelLinear (∑ p ∈ c.support, c p • bundledTorusCharacter p)
  simp only [map_sum, map_sub, map_smul, bundledCharacterSynthesis_single]
  apply Finset.sum_congr rfl
  intro p hp
  change c p • bundledTorusCharacter (p.1+1,p.2-1) - c p • bundledTorusCharacter p =
    c p • ambientLaurentKernel (bundledTorusCharacter (p.1,p.2))
  rw [ambientLaurentKernel_character]
  apply Subtype.ext
  ext z
  change c p * torusCharacter (p.1+1,p.2-1) z - c p * torusCharacter p z =
    c p * (torusCharacter (p.1+1,p.2-1) z - torusCharacter p z)
  ring

theorem exists_corrected_torus_coefficient_bounds (γ : ℤ →₀ ℝ) (θ : ℝ)
    (hθ : θ < 1/4) (h0 : |γ 0 - 1| ≤ θ) (hs : ∀ n : ℤ, n ≠ 0 → |γ n| ≤ θ)
    (q : torusCharacterAlgebra) (hq : ∀ z, (q.val z).im = 0)
    (ha : ∀ z, q.val z.swap = -q.val z)
    (c : (ℤ × ℤ) →₀ ℂ) (hc : bundledCharacterSynthesis c = q) :
    ∃ d k : (ℤ × ℤ) →₀ ℂ,
      (∀ z, ((bundledCharacterSynthesis d).val z).im = 0) ∧
      (∀ z, (bundledCharacterSynthesis d).val z.swap = -(bundledCharacterSynthesis d).val z) ∧
      weightedCharacterMarginal γ (bundledCharacterSynthesis d) = characterMarginal q.val ∧
      torusCoefficientMass (d-c) ≤ 4*θ * torusCoefficientMass c ∧
      torusCoefficientMass d ≤ 2 * torusCoefficientMass c ∧
      bundledCharacterSynthesis k = ambientLaurentKernel (bundledCharacterSynthesis d) ∧
      torusCoefficientMass k ≤ 4 * torusCoefficientMass c := by
  obtain ⟨r, qhat, heq, hreal, hanti, hexact, hmass⟩ :=
    exists_weighted_correction_mass_bound γ θ hθ h0 hs q hq ha c hc
  let d := c + torusCorrectionCoefficients r
  have hd : bundledCharacterSynthesis d = qhat := by
    exact (map_add bundledCharacterSynthesis c (torusCorrectionCoefficients r)).trans
      ((congrArg₂ (fun a b : torusCharacterAlgebra => a+b) hc
        (torusCorrectionCoefficients_synthesis r)).trans heq.symm)
  have hcorr : torusCoefficientMass (torusCorrectionCoefficients r) ≤
      4*θ * torusCoefficientMass c := (torusCorrectionCoefficients_mass_le r).trans hmass
  have hdsub : d-c = torusCorrectionCoefficients r := by dsimp [d]; abel
  have hdsize : torusCoefficientMass d ≤ 2 * torusCoefficientMass c := by
    have ht := torusCoefficientMass_add_le c (torusCorrectionCoefficients r)
    have hn := torusCoefficientMass_nonneg c
    change torusCoefficientMass d ≤ _ at ht
    nlinarith
  refine ⟨d, laurentKernelCoefficients d, ?_, ?_, ?_, ?_, hdsize,
    laurentKernelCoefficients_synthesis d, ?_⟩
  · simpa only [hd] using hreal
  · simpa only [hd] using hanti
  · exact (congrArg (weightedCharacterMarginal γ) hd).trans hexact
  · rw [hdsub]; exact hcorr
  · have hk := laurentKernelCoefficients_mass_le d
    linarith

end CStarAbsorption
