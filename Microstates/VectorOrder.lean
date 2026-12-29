import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# From displacement bounds to operator order

A vector functional, viewed as a continuous real linear map, evaluates the
operator series term by term. Its values are real, even for signed weights.
-/

namespace Microstates.VectorOrder

open ContinuousLinearMap
open scoped InnerProductSpace

variable {G H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => (H →L[ℂ] H)

/-- The positive operator representing squared displacement. -/
noncomputable def diff (W : G → Op) (g : G) : Op := star (1 - W g) * (1 - W g)

noncomputable def form (x : H) : Op →L[ℝ] ℂ :=
  ((innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ H x)).restrictScalars ℝ

omit [CompleteSpace H] in
theorem form_apply (x : H) (T : Op) : form x T = ⟪x, T x⟫_ℂ := rfl

variable [Group G] (ρ : G →* H ≃ₗᵢ[ℂ] H) (W : G → H →L[ℂ] H)
  (hw : ∀ g x, W g x = ρ g x)

include hw

theorem form_diff (x : H) (g : G) : form x (diff W g) = (↑(‖ρ g x - x‖ ^ 2) : ℂ) := by
  rw [form_apply, diff, mul_apply, star_eq_adjoint, adjoint_inner_right,
    inner_self_eq_norm_sq_to_K, sub_apply, one_apply, hw, norm_sub_rev, ← RCLike.ofReal_pow]
  rfl

theorem form_series (μ : G → ℝ) (hs : Summable (fun g ↦ μ g • diff W g)) (x : H) :
    form x (∑' g, μ g • diff W g) = (↑(∑' g, μ g * ‖ρ g x - x‖ ^ 2) : ℂ) := by
  rw [← ((form x).hasSum hs.hasSum).tsum_eq, Complex.ofReal_tsum]
  apply tsum_congr
  intro g
  rw [map_smul, form_diff ρ W hw, Complex.real_smul, Complex.ofReal_mul]

theorem form_finite (K : ℝ) (F : Finset G) (x : H) :
    form x (K • ∑ g ∈ F, diff W g) = (↑(K * ∑ g ∈ F, ‖ρ g x - x‖ ^ 2) : ℂ) := by
  rw [map_smul, map_sum, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_sum]
  simp only [form_diff ρ W hw]

/-- Vector tests imply the operator inequality in the given representation. -/
theorem le_of_forall (μ : G → ℝ) (K : ℝ) (F : Finset G)
    (hs : Summable (fun g ↦ μ g • diff W g))
    (hx : ∀ x : H, (∑' g, μ g * ‖ρ g x - x‖ ^ 2) ≤ K * ∑ g ∈ F, ‖ρ g x - x‖ ^ 2) :
    (∑' g, μ g • diff W g) ≤ K • (∑ g ∈ F, diff W g) := by
  rw [ContinuousLinearMap.le_def, isPositive_iff_complex]
  intro x
  rw [← inner_conj_symm (𝕜 := ℂ) _ x, ← form_apply, map_sub, form_finite ρ W hw,
    form_series ρ W hw μ hs, ← Complex.ofReal_sub, Complex.conj_ofReal]
  exact ⟨rfl, sub_nonneg.mpr (hx x)⟩

end Microstates.VectorOrder
