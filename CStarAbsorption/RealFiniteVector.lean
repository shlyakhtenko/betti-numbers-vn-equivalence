import CStarAbsorption.FiniteSupportCocycle
import Complementation.Operator.RegularAction

/-! # Real finite-support vectors in the concrete group Hilbert space -/
namespace CStarAbsorption
open Complementation

noncomputable def realFiniteVector (G : Type*) : (G →₀ ℝ) →ₗ[ℝ] GroupHilbert G where
  toFun f := ⟨fun g => (f g : ℂ), by
    classical
    apply memℓp_gen
    apply summable_of_ne_finset_zero (s := f.support)
    intro g hg
    simp [Finsupp.notMem_support_iff.mp hg]⟩
  map_add' f h := lp.ext (funext (fun g => by change ((f g + h g : ℝ) : ℂ) = (f g : ℂ) + (h g : ℂ); exact Complex.ofReal_add _ _))
  map_smul' r f := lp.ext (funext (fun g => by simp))

theorem realFiniteVector_apply (G : Type*) (f : G →₀ ℝ) (g : G) :
    realFiniteVector G f g = (f g : ℂ) := rfl

theorem realFiniteVector_injective (G : Type*) : Function.Injective (realFiniteVector G) := by
  intro f h he
  ext g
  exact Complex.ofReal_injective (congrArg (fun v : GroupHilbert G => v g) he)

theorem realFiniteVector_regular (G : Type*) [Group G] (g : G) (f : G →₀ ℝ) :
    realFiniteVector G (finiteRegularAction G g f) = leftRegular g (realFiniteVector G f) := by
  apply lp.ext
  rfl

theorem realFiniteVector_norm_sq (G : Type*) (f : G →₀ ℝ) :
    ‖realFiniteVector G f‖ ^ 2 = ∑ g ∈ f.support, (f g) ^ 2 := by
  classical
  have ht : ‖realFiniteVector G f‖ ^ 2 = ∑' g, (f g) ^ 2 := by
    simpa [realFiniteVector_apply, Complex.norm_real, Real.norm_eq_abs,
      Real.rpow_two] using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal)
        (realFiniteVector G f)
  rw [ht]
  exact tsum_eq_sum (fun g hg => by simp [Finsupp.notMem_support_iff.mp hg])

theorem realFiniteVector_real (G : Type*) (f : G →₀ ℝ) (g : G) :
    (realFiniteVector G f g).im = 0 := rfl

theorem realFiniteVector_regular_norm (G : Type*) [Group G] (g : G) (f : G →₀ ℝ) :
    ‖realFiniteVector G (finiteRegularAction G g f)‖ = ‖realFiniteVector G f‖ := by
  rw [realFiniteVector_regular]
  exact (leftRegular g).norm_map _

theorem realFiniteVector_single (G : Type*) (g : G) (r : ℝ) :
    realFiniteVector G (Finsupp.single g r) = r • groupDelta g := by
  classical
  apply lp.ext
  funext h
  by_cases he : g = h
  · subst h; simp [realFiniteVector_apply, groupDelta_eq_single, lp.single_apply]
  · simp [realFiniteVector_apply, groupDelta_eq_single, lp.single_apply, Ne.symm he]

/-- Real finite-support vectors are dense among vectors with real coordinates. -/
theorem exists_realFiniteVector_approx (G : Type*) (ξ : GroupHilbert G)
    (hξ : ∀ g, (ξ g).im = 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ f : G →₀ ℝ, ‖realFiniteVector G f - ξ‖ < ε := by
  classical
  obtain ⟨s, hs⟩ := (Metric.tendsto_nhds.mp (groupHilbert_hasSum ξ) ε hε).exists
  refine ⟨∑ g ∈ s, Finsupp.single g (ξ g).re, ?_⟩
  have he : realFiniteVector G (∑ g ∈ s, Finsupp.single g (ξ g).re) =
      ∑ g ∈ s, ξ g • groupDelta g := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro g hg
    rw [realFiniteVector_single, ← IsScalarTower.algebraMap_smul ℂ]
    change ((ξ g).re : ℂ) • groupDelta g = ξ g • groupDelta g
    have hr : ((ξ g).re : ℂ) = ξ g := by
      simpa only [hξ g, Complex.ofReal_zero, zero_mul, add_zero] using Complex.re_add_im (ξ g)
    rw [hr]
  rw [he]
  simpa only [dist_eq_norm] using hs

/-- Approximation by real finite support preserves the two strict estimates
needed at the end of the resolvent construction. -/
theorem exists_realFiniteVector_small_residual (G : Type*)
    (R : GroupHilbert G →L[ℂ] GroupHilbert G) (ξ y : GroupHilbert G)
    (hξ : ∀ g, (ξ g).im = 0) (η : ℝ) (hη : 0 < η)
    (hx : ‖ξ‖ < η / 2) (hy : ‖R ξ - y‖ < η / 2) :
    ∃ f : G →₀ ℝ, ‖realFiniteVector G f‖ < η ∧ ‖R (realFiniteVector G f) - y‖ < η := by
  let ε : ℝ := η / (2 * (1 + ‖R‖))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have heq : (1 + ‖R‖) * ε = η / 2 := by
    dsimp [ε]
    field_simp
  obtain ⟨f, hf⟩ := exists_realFiniteVector_approx G ξ hξ ε hε
  refine ⟨f, ?_, ?_⟩
  · have hεle : ε ≤ η / 2 := by nlinarith [norm_nonneg R]
    have hb := norm_le_norm_sub_add (realFiniteVector G f) ξ
    linarith
  · have hb := norm_sub_le_norm_sub_add_norm_sub (R (realFiniteVector G f)) (R ξ) y
    have hop : ‖R (realFiniteVector G f) - R ξ‖ ≤ ‖R‖ * ε := by
      rw [← map_sub]
      exact (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left hf.le (norm_nonneg R))
    nlinarith

end CStarAbsorption
