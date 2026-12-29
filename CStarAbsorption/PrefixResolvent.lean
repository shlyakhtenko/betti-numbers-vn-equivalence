import CStarAbsorption.CutoffIntegral
import CStarAbsorption.ShortWordMoments

/-! # Resolvent smallness for the actual prefix operators -/
namespace CStarAbsorption
open Complementation Filter
open scoped ComplexOrder CStarAlgebra

noncomputable abbrev groupOperatorSpectralOrder (G : Type*) :
    PartialOrder (GroupHilbert G →L[ℂ] GroupHilbert G) := CStarAlgebra.spectralOrder _

attribute [instance] groupOperatorSpectralOrder

noncomputable abbrev groupOperatorStarOrderedRing (G : Type*) :
    StarOrderedRing (GroupHilbert G →L[ℂ] GroupHilbert G) := CStarAlgebra.spectralOrderedRing _

attribute [instance] groupOperatorStarOrderedRing

noncomputable abbrev groupHilbertNontrivial (G : Type*) [Group G] : Nontrivial (GroupHilbert G) :=
  ⟨⟨groupDelta (1 : G), 0, by
    intro h
    have hn := groupDelta_norm (1 : G)
    rw [h, norm_zero] at hn
    norm_num at hn⟩⟩

attribute [instance] groupHilbertNontrivial

noncomputable abbrev groupOperatorIsometricCFC (G : Type*) [Group G] :
    IsometricContinuousFunctionalCalculus ℝ (GroupHilbert G →L[ℂ] GroupHilbert G) IsSelfAdjoint :=
  IsSelfAdjoint.instIsometricContinuousFunctionalCalculus

attribute [instance] groupOperatorIsometricCFC

noncomputable abbrev groupOperatorNonnegSpectrum (G : Type*) [Group G] :
    NonnegSpectrumClass ℝ (GroupHilbert G →L[ℂ] GroupHilbert G) :=
  CStarAlgebra.instNonnegSpectrumClass

attribute [instance] groupOperatorNonnegSpectrum

noncomputable def groupVectorPositiveMap (G : Type*) [Group G] :
    (GroupHilbert G →L[ℂ] GroupHilbert G) →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀ (groupVectorFunctionalCLM G).toLinearMap (by
    intro b hb
    obtain ⟨a, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hb
    apply Complex.nonneg_iff.mpr
    refine ⟨groupVectorFunctional_square_nonneg a, ?_⟩
    change 0 = (groupVectorFunctional (star a * a)).im
    rw [groupVectorFunctional_star_mul]
    exact (inner_self_im (𝕜 := ℂ) _).symm)

theorem groupVectorPositiveMap_one (G : Type*) [Group G] : groupVectorPositiveMap G 1 = 1 :=
  groupVectorFunctional_one G

noncomputable def normalizedPrefixSquare {ι : Type*} (a b : ι) (M n : ℕ) :
    GroupHilbert (FreeGroup ι) →L[ℂ] GroupHilbert (FreeGroup ι) :=
  (2*(n+1) : ℝ)⁻¹ • (fullPrefixSum a b M n * star (fullPrefixSum a b M n))

theorem normalizedPrefixSquare_nonneg {ι : Type*} (a b : ι) (M n : ℕ) :
    0 ≤ normalizedPrefixSquare a b M n := by
  unfold normalizedPrefixSquare
  rw [← cfc_const_mul_id _ _ (IsSelfAdjoint.of_nonneg (mul_star_self_nonneg _))]
  apply cfc_nonneg
  intro s hs
  have hs0 := spectrum_nonneg_of_nonneg (mul_star_self_nonneg (fullPrefixSum a b M n)) hs
  positivity

theorem normalizedPrefixSquare_moments {ι : Type*} [DecidableEq ι]
    (a b : ι) (hab : a ≠ b) (M : ℕ → ℕ) (hM : ∀ n, 1 < M n)
    (hlim : Tendsto M atTop atTop) (p : ℕ) :
    Tendsto (fun n => groupVectorPositiveMap (FreeGroup ι)
      ((normalizedPrefixSquare a b (M n) n)^p)) atTop (nhds (catalan p : ℂ)) := by
  have h := fullPrefix_moments_tendsto_catalan a b hab M hM hlim p
  apply h.congr'
  apply Eventually.of_forall
  intro n
  change _ = (groupVectorFunctionalCLM (FreeGroup ι)).toLinearMap
    (((2*(n+1) : ℝ)⁻¹ • (fullPrefixSum a b (M n) n * star (fullPrefixSum a b (M n) n)))^p)
  rw [smul_pow, LinearMap.map_smul_of_tower, inv_pow]
  rfl

theorem normalizedPrefixSquare_rescale {ι : Type*} (a b : ι) (M n : ℕ) :
    (2*(n+1) : ℝ) • normalizedPrefixSquare a b M n =
      fullPrefixSum a b M n * star (fullPrefixSum a b M n) := by
  rw [normalizedPrefixSquare, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

theorem fullPrefix_resolvent_trace_tendsto_zero {ι : Type*} [DecidableEq ι]
    (a b : ι) (hab : a ≠ b) (M : ℕ → ℕ) (hM : ∀ n, 1 < M n)
    (hlim : Tendsto M atTop atTop) :
    Tendsto (fun n => (groupVectorFunctionalCLM (FreeGroup ι)
      (Ring.inverse (1 + fullPrefixSum a b (M n) n * star (fullPrefixSum a b (M n) n)))).re)
      atTop (nhds 0) := by
  have ht : Tendsto (fun n : ℕ => (2*(n+1) : ℝ)) atTop atTop :=
    (tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop
      (by norm_num : (0 : ℝ) < 2)
  have h := resolvent_trace_tendsto_zero_of_catalan_moments
    (groupVectorPositiveMap (FreeGroup ι)) (groupVectorPositiveMap_one _)
    (fun n => normalizedPrefixSquare a b (M n) n)
    (fun n => normalizedPrefixSquare_nonneg a b (M n) n)
    (fun n => (2*(n+1) : ℝ)) (fun n => by positivity) ht
    (normalizedPrefixSquare_moments a b hab M hM hlim)
  apply h.congr'
  apply Eventually.of_forall
  intro n
  change (groupVectorFunctionalCLM (FreeGroup ι)
    (Ring.inverse (1 + (2*(n+1) : ℝ) • normalizedPrefixSquare a b (M n) n))).re = _
  rw [normalizedPrefixSquare_rescale]

theorem isUnit_one_add_positive {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (a : B) (ha : 0 ≤ a) : IsUnit (1+a) := by
  have hsa : IsSelfAdjoint a := .of_nonneg ha
  have h : IsUnit (cfc (fun s : ℝ => 1+s) a) :=
    (isUnit_cfc_iff _ a (by fun_prop) hsa).mpr (fun s hs => by
      have hs0 := spectrum_nonneg_of_nonneg ha hs
      positivity)
  rw [cfc_const_add (1 : ℝ) (fun s : ℝ => s) a continuous_id.continuousOn hsa,
    cfc_id' ℝ a hsa, map_one] at h
  exact h

theorem resolvent_operator_residual {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (R : B) :
    R * (star R * Ring.inverse (1+R*star R)) - 1 = -Ring.inverse (1+R*star R) := by
  have hu := isUnit_one_add_positive (R*star R) (mul_star_self_nonneg R)
  apply eq_neg_iff_add_eq_zero.mpr
  calc
    _ = (1+R*star R)*Ring.inverse (1+R*star R)-1 := by noncomm_ring
    _ = 0 := by rw [Ring.mul_inverse_cancel _ hu, sub_self]

theorem resolvent_operator_energy {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (R : B) :
    star (star R * Ring.inverse (1+R*star R)) * (star R * Ring.inverse (1+R*star R)) +
      star (R * (star R * Ring.inverse (1+R*star R)) - 1) *
        (R * (star R * Ring.inverse (1+R*star R)) - 1) =
      Ring.inverse (1+R*star R) := by
  have hu := isUnit_one_add_positive (R*star R) (mul_star_self_nonneg R)
  have hs : star (Ring.inverse (1+R*star R)) = Ring.inverse (1+R*star R) :=
    (((show IsSelfAdjoint (1 : B) from by simp [IsSelfAdjoint]).add (IsSelfAdjoint.of_nonneg (mul_star_self_nonneg R))).ringInverse).star_eq
  rw [resolvent_operator_residual, star_neg, neg_mul_neg, star_mul, star_star, hs]
  calc
    _ = Ring.inverse (1+R*star R)*(1+R*star R)*Ring.inverse (1+R*star R) := by
      noncomm_ring
    _ = _ := by rw [Ring.inverse_mul_cancel _ hu, one_mul]

noncomputable def resolventVector {G : Type*} [Group G]
    (R : GroupHilbert G →L[ℂ] GroupHilbert G) : GroupHilbert G :=
  (star R * Ring.inverse (1+R*star R)) (groupDelta (1 : G))

theorem resolventVector_energy {G : Type*} [Group G]
    (R : GroupHilbert G →L[ℂ] GroupHilbert G) :
    ‖resolventVector R‖^2 + ‖R (resolventVector R) - groupDelta (1 : G)‖^2 =
      (groupVectorFunctionalCLM G (Ring.inverse (1+R*star R))).re := by
  have h := congrArg (fun A => (groupVectorFunctional A).re) (resolvent_operator_energy R)
  dsimp only at h
  rw [groupVectorFunctional_add, Complex.add_re, groupVectorFunctional_square_re,
    groupVectorFunctional_square_re] at h
  simpa only [resolventVector, ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.one_apply, groupVectorFunctionalCLM_apply] using h

theorem fullPrefix_exists_small_resolventVector {ι : Type*} [DecidableEq ι]
    (a b : ι) (hab : a ≠ b) (M : ℕ → ℕ) (hM : ∀ n, 1 < M n)
    (hlim : Tendsto M atTop atTop) (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, ‖resolventVector (fullPrefixSum a b (M n) n)‖ < ε ∧
      ‖fullPrefixSum a b (M n) n (resolventVector (fullPrefixSum a b (M n) n)) -
        groupDelta (1 : FreeGroup ι)‖ < ε := by
  obtain ⟨n, hn⟩ := ((fullPrefix_resolvent_trace_tendsto_zero a b hab M hM hlim).eventually
    (eventually_lt_nhds (sq_pos_of_pos hε))).exists
  have he := resolventVector_energy (fullPrefixSum a b (M n) n)
  refine ⟨n, ?_, ?_⟩
  · nlinarith [sq_nonneg (‖fullPrefixSum a b (M n) n
      (resolventVector (fullPrefixSum a b (M n) n)) - groupDelta (1 : FreeGroup ι)‖),
      norm_nonneg (resolventVector (fullPrefixSum a b (M n) n))]
  · nlinarith [sq_nonneg (‖resolventVector (fullPrefixSum a b (M n) n)‖),
      norm_nonneg (fullPrefixSum a b (M n) n
        (resolventVector (fullPrefixSum a b (M n) n)) - groupDelta (1 : FreeGroup ι))]

end CStarAbsorption
