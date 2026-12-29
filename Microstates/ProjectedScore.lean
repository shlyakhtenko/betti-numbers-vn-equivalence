import Microstates.FisherBound

namespace Microstates.ProjectedScore
open FisherCut LogTail MeasureTheory
variable {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup D] [NormedSpace ℂ D]

theorem residual (A B : E →L[ℂ] D) (U : E →L[ℂ] E) (V : D →L[ℂ] D)
    (hu : ∀ x, ‖U x‖ ≤ ‖x‖) (hv : ∀ x, ‖V x‖ ≤ ‖x‖)
    (S : E) (W : D) (hW : V W = W) (hb : B (U S) = V (B S))
    {L M t : ℝ} (hd : ‖A-B‖ ≤ L*t) (hw : ‖B S-W‖ ≤ M*t) :
    ‖A (U S-S)‖ ≤ 2 * (L * ‖S‖ + M) * t := by
  have h1 := ((A-B).le_opNorm (U S)).trans (mul_le_mul hd (hu S)
    (norm_nonneg _) ((norm_nonneg _).trans hd))
  have h2 := ((A-B).le_opNorm S).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg S))
  have h3 := (hv (B S - W)).trans hw
  rw [map_sub,hW,← hb] at h3
  have e : A (U S-S) = ((A-B) (U S) + (B (U S)-W)) - ((A-B) S + (B S-W)) := by
    rw [map_sub,ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply]
    abel
  rw [e]
  exact (norm_sub_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add h1 h3))
    ((norm_add_le _ _).trans (add_le_add h2 hw))).trans_eq (by ring))

theorem estimate (A B : E →L[ℂ] D) (U : E →L[ℂ] E) (V : D →L[ℂ] D)
    (hu : ∀ x, ‖U x‖ ≤ ‖x‖) (hv : ∀ x, ‖V x‖ ≤ ‖x‖)
    (S : E) (W : D) (hW : V W = W) (hb : B (U S) = V (B S))
    {L M u : ℝ} (hd : ‖A-B‖ ≤ L * level u ^ 2) (hw : ‖B S-W‖ ≤ M * level u ^ 2)
    (P : E →L[ℂ] E) (hp : ∀ v, ‖P v‖ ≤ ‖v‖) (hcut : ∀ v, level u * ‖P v‖ ≤ ‖A v‖)
    {μ : Measure ℝ} {r : ℝ} (hr : r ≤ ‖P S‖^2 + mass μ u) :
    r ≤ ‖U S‖^2 + mass μ u + 2 * ‖S‖ * (2 * (L * ‖S‖ + M)) * level u :=
  FisherBound.score (J := fun _ => ‖U S‖^2) A P hp hcut (U S) S
    (residual A B U V hu hv S W hW hb hd hw) hr le_rfl

end Microstates.ProjectedScore
