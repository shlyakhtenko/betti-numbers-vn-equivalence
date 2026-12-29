import Mathlib.Analysis.InnerProductSpace.Positive
import FreeComplements.Operator.FoxGap
import FreeComplements.Group.WordGeometry

/-! # Conjugation transport and positivity of the general Fox gap -/
namespace FreeComplements
open Complementation
open scoped ComplexOrder
variable {I : Type*} [DecidableEq I] [Fintype I]

theorem foxRow_conjugate (a b : FreeGroup I) :
    foxRow (a * b * a⁻¹) =
      (1 - leftRegularOperator (a * b * a⁻¹)).comp (foxRow a) +
        (leftRegularOperator a).comp (foxRow b) := by
  apply ContinuousLinearMap.ext
  intro k
  simp only [foxRow, foxDerivative_conjugate, map_add, map_mul, map_sub, map_one,
    groupRingRegular_of, ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.mul_apply, Finset.sum_add_distrib,
    map_sum, leftRegularOperator_mul]

theorem foxRow_conjugate_adjoint (a b : FreeGroup I) (ξ : GroupHilbert (FreeGroup I)) :
    (foxRow (a * b * a⁻¹)).adjoint ξ =
      (foxRow a).adjoint ((1 - leftRegularOperator (a * b * a⁻¹)⁻¹) ξ) +
        (foxRow b).adjoint (leftRegularOperator a⁻¹ ξ) := by
  rw [foxRow_conjugate]
  simp only [map_add, ContinuousLinearMap.adjoint_comp, map_sub,
    ContinuousLinearMap.adjoint_one, leftRegularOperator_adjoint,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply]
omit [DecidableEq I] [Fintype I] in
theorem regular_one_sub_inverse_norm {G : Type*} [Group G] (g : G) (ξ : GroupHilbert G) :
    ‖(1 - leftRegularOperator g⁻¹) ξ‖ = ‖(leftRegularOperator g - 1) ξ‖ := by
  change ‖ξ - leftRegular g⁻¹ ξ‖ = ‖leftRegular g ξ - ξ‖
  rw [norm_sub_rev, regular_inverse_displacement]

theorem foxRow_conjugate_adjoint_norm_le (a b : FreeGroup I)
    (ξ : GroupHilbert (FreeGroup I)) :
    ‖(foxRow b).adjoint (leftRegularOperator a⁻¹ ξ)‖ ≤
      (1 + 2 * Real.sqrt (Fintype.card I) * ‖foxRow a‖) *
        ‖(foxRow (a * b * a⁻¹)).adjoint ξ‖ := by
  have he : (foxRow b).adjoint (leftRegularOperator a⁻¹ ξ) =
      (foxRow (a * b * a⁻¹)).adjoint ξ -
        (foxRow a).adjoint ((1 - leftRegularOperator (a * b * a⁻¹)⁻¹) ξ) := by
    rw [foxRow_conjugate_adjoint]
    abel
  rw [he]
  have hb := (foxRow a).adjoint.le_opNorm ((1 - leftRegularOperator (a * b * a⁻¹)⁻¹) ξ)
  rw [ContinuousLinearMap.adjoint.norm_map, regular_one_sub_inverse_norm] at hb
  have hc := mul_le_mul_of_nonneg_left
    (fox_fundamental_displacement_le (a * b * a⁻¹) ξ) (norm_nonneg (foxRow a))
  have ht := norm_sub_le ((foxRow (a * b * a⁻¹)).adjoint ξ)
    ((foxRow a).adjoint ((1 - leftRegularOperator (a * b * a⁻¹)⁻¹) ξ))
  nlinarith only [hb, hc, ht]
noncomputable def generalFoxGap {n : ℕ} (g : FreeGroup (Fin n)) : ℝ :=
  cyclicFoxGap n (FreeGroup.norm (cyclicCore g)) /
    (1 + 2 * Real.sqrt n * ‖foxRow (cyclicConjugator g)‖)

omit [DecidableEq I] [Fintype I] in
theorem freeGroup_fox_gap {n : ℕ} {g : FreeGroup (Fin n)} (hg : RootFree g) :
    0 < generalFoxGap g ∧ ∀ ξ : GroupHilbert (FreeGroup (Fin n)),
      generalFoxGap g * ‖ξ‖ ≤ ‖(foxRow g).adjoint ξ‖ := by
  have hc := freeGroup_cyclic_fox_gap ((cyclicCore_rootFree_iff g).mpr hg)
    (by rw [cyclicCore_toWord]; exact cyclicCore_isCyclicallyReduced g)
  have hd : 0 < 1 + 2 * Real.sqrt n * ‖foxRow (cyclicConjugator g)‖ := by positivity
  constructor
  · exact div_pos hc.1 hd
  · intro ξ
    have hb := hc.2 (leftRegularOperator (cyclicConjugator g)⁻¹ ξ)
    change cyclicFoxGap n (FreeGroup.norm (cyclicCore g)) *
      ‖leftRegular (cyclicConjugator g)⁻¹ ξ‖ ≤ _ at hb
    rw [(leftRegular (cyclicConjugator g)⁻¹).norm_map] at hb
    have ht := foxRow_conjugate_adjoint_norm_le (cyclicConjugator g) (cyclicCore g) ξ
    rw [cyclicConjugator_core, Fintype.card_fin] at ht
    unfold generalFoxGap
    rw [div_mul_eq_mul_div, div_le_iff₀ hd]
    nlinarith only [hb, ht]
noncomputable def foxLaplacian (g : FreeGroup I) :
    GroupHilbert (FreeGroup I) →L[ℂ] GroupHilbert (FreeGroup I) :=
  (foxRow g).comp (foxRow g).adjoint

theorem foxLaplacian_re_inner (g : FreeGroup I) (ξ : GroupHilbert (FreeGroup I)) :
    RCLike.re (inner ℂ (foxLaplacian g ξ) ξ) = ‖(foxRow g).adjoint ξ‖ ^ 2 := by
  change RCLike.re (inner ℂ (foxRow g ((foxRow g).adjoint ξ)) ξ) = _
  rw [← ContinuousLinearMap.adjoint_inner_right, ← norm_sq_eq_re_inner]

omit [DecidableEq I] [Fintype I] in
theorem freeGroup_foxLaplacian_quadratic_lower {n : ℕ} {g : FreeGroup (Fin n)}
    (hg : RootFree g) (ξ : GroupHilbert (FreeGroup (Fin n))) :
    generalFoxGap g ^ 2 * ‖ξ‖ ^ 2 ≤ RCLike.re (inner ℂ (foxLaplacian g ξ) ξ) := by
  rw [foxLaplacian_re_inner]
  have h := freeGroup_fox_gap hg
  have hs := mul_self_le_mul_self (mul_nonneg h.1.le (norm_nonneg ξ)) (h.2 ξ)
  nlinarith only [hs]
omit [DecidableEq I] [Fintype I] in
theorem freeGroup_foxLaplacian_lower {n : ℕ} {g : FreeGroup (Fin n)}
    (hg : RootFree g) :
    generalFoxGap g ^ 2 • (1 : GroupHilbert (FreeGroup (Fin n)) →L[ℂ] _) ≤
      foxLaplacian g := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
  refine ⟨(ContinuousLinearMap.isPositive_self_comp_adjoint (foxRow g)).isSelfAdjoint.sub
    (show IsSelfAdjoint (generalFoxGap g ^ 2 •
      (1 : GroupHilbert (FreeGroup (Fin n)) →L[ℂ] _)) from
      (ContinuousLinearMap.isPositive_one.smul_of_nonneg
        (show (0 : ℂ) ≤ ((generalFoxGap g ^ 2 : ℝ) : ℂ) by
          exact_mod_cast sq_nonneg (generalFoxGap g))).isSelfAdjoint), ?_⟩
  intro ξ
  simpa only [ContinuousLinearMap.reApplyInnerSelf_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
    RCLike.real_smul_eq_coe_smul (K := ℂ), inner_sub_left, inner_smul_real_left,
    map_sub, RCLike.smul_re, smul_eq_mul, RCLike.mul_re, RCLike.ofReal_re,
    RCLike.ofReal_im, zero_mul, sub_zero, ← norm_sq_eq_re_inner] using
    sub_nonneg.mpr (freeGroup_foxLaplacian_quadratic_lower hg ξ)
end FreeComplements
