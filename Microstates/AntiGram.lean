import Microstates.ProjectionIntegral
import Mathlib.Analysis.InnerProductSpace.Dual

namespace Microstates.AntiGram
open ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace
noncomputable section
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] (U : H →L⋆[ℂ] K)

def form : H →L⋆[ℂ] H →L[ℂ] ℂ :=
  (flip (show H →L[ℂ] K →L[ℂ] ℂ from (innerSL ℂ).comp U)).comp U

def X : H →L[ℂ] H := continuousLinearMapOfBilin (form U)

theorem pair (x y : H) : ⟪X U x, y⟫_ℂ = ⟪U y, U x⟫_ℂ := by
  rw [X, continuousLinearMapOfBilin_apply]
  rfl

theorem nonneg : 0 ≤ X U := by
  rw [nonneg_iff_isPositive, isPositive_iff_complex]
  intro x
  rw [pair, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  exact ⟨rfl, sq_nonneg _⟩

theorem le {P : H →L[ℂ] H} (hp : IsStarProjection P) (bound : ∀ x, ‖U x‖ ≤ ‖P x‖) :
    X U ≤ P := by
  rw [ContinuousLinearMap.le_def, isPositive_iff_complex]
  intro x
  have hP : ⟪P x, x⟫_ℂ = ⟪P x, P x⟫_ℂ := by
    rw [ProjectionIntegral.proj_inner hp, ← adjoint_inner_left, ← star_eq_adjoint,
      hp.isSelfAdjoint.star_eq]
  rw [sub_apply, inner_sub_left, hP, pair, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, ← RCLike.ofReal_pow,
    ← RCLike.ofReal_sub, RCLike.ofReal_re]
  exact ⟨rfl, sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (bound x) 2)⟩

end
end Microstates.AntiGram
