import Microstates.WickLimit
import CStarAbsorption.TraceGNSDenseRange

namespace Microstates.CircleProduct
open CStarAbsorption Filter
open scoped ComplexOrder Topology
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)

theorem times {a b : ℕ → A} {x y : A} {M : ℝ} (bound : ∀ n, ‖a n‖ ≤ M)
    (ha : Tendsto (fun n => J (a n)) atTop (𝓝 (J x)))
    (hb : Tendsto (fun n => J (b n)) atTop (𝓝 (J y))) :
    Tendsto (fun n => J (a n * b n)) atTop (𝓝 (J (x*y))) := by
  have l := (tendsto_const_nhds (x := M)).mul (tendsto_iff_norm_sub_tendsto_zero.mp hb)
  have r := (tendsto_const_nhds (x := ‖y‖)).mul (tendsto_iff_norm_sub_tendsto_zero.mp ha)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ (by simpa using l.add r :
    Tendsto (fun n => M * ‖J (b n) - J y‖ + ‖y‖ * ‖J (a n) - J x‖) atTop (𝓝 0))
  intro n
  simp only [← map_sub]
  rw [show a n * b n - x*y = a n * (b n-y) + (a n-x)*y by
    rw [mul_sub,sub_mul,sub_add_sub_cancel], map_add]
  apply (norm_add_le _ _).trans
  simp only [traceHilbertInclusion_norm_eq_preHilbert]
  exact add_le_add ((tracePreHilbert_mul_norm_le τ _ _).trans
    (mul_le_mul_of_nonneg_right (bound n) (norm_nonneg _))) (tracePreHilbert_right_mul_norm_le τ _ _)

theorem adjoint {a : ℕ → A} {x : A}
    (ha : Tendsto (fun n => J (a n)) atTop (𝓝 (J x))) :
    Tendsto (fun n => J (star (a n))) atTop (𝓝 (J (star x))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at ha ⊢
  simpa only [← map_sub, ← star_sub, traceHilbertInclusion_norm_eq_preHilbert,
    tracePreHilbert_star_norm] using ha

end
end Microstates.CircleProduct
