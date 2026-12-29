import Microstates.CocycleRates

namespace Microstates.CutRotation
open Complementation FreeComplements CocycleRates RotationEstimate
open scoped Microstates.ProductOrder
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 900000
noncomputable section
variable {G : Type} [Group G] {m : ℕ} (c : Fin m → G → GroupHilbert G)
    {F : Finset G} {K t : ℝ} {g : G}

theorem bound (hc : ∀ j, IsRegularCocycle (c j)) (hK : 0 ≤ K)
    (ho : Laplacian.weighted (fun h => ∑ a ∈ F, row c a h) ≤ K • Laplacian.generators F)
    (ht : 0 ≤ t) (hg : g ∈ F) (E : Finset G) :
    (2 * ∫ s in (0:ℝ)..t, ∑ h ∈ E, row c g h * defect (‖vec c h‖^2) s) ≤
      K * t^2 * ∑ a ∈ F, ‖vec c a‖^2 := by
  let μ := fun h => ∑ a ∈ F, row c a h
  have hp (h : G) : 0 ≤ μ h := Finset.sum_nonneg fun a _ => row_nonneg c a h
  have hs : Summable μ := summable_sum (f := row c) (fun i _ => (mass c i).summable)
  calc
    _ ≤ 2 * ∫ s in (0:ℝ)..t, K * (s * ∑ a ∈ F, ‖vec c a‖^2) := by
      refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on ht
        (Continuous.intervalIntegrable (by unfold defect; fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) ?_) (by norm_num)
      intro s hs'
      have nn (h : G) := defect_nonneg (sq_nonneg ‖vec c h‖) hs'.1
      have sm := RotationEstimate.summable hs hp (fun h => sq_nonneg ‖vec c h‖) hs'.1
      refine le_trans (b := weighted μ (fun h => ‖vec c h‖^2) s) ?_ ?_
      · refine le_trans ?_ (sm.sum_le_tsum E (fun h _ => mul_nonneg (hp h) (nn h)))
        exact Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun a => row c a h) (fun a _ => row_nonneg c a h) hg) (nn h)
      refine (scalar c hc ho s hs'.1).trans (mul_le_mul_of_nonneg_left ?_ hK)
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun _ _ => defect_le _ _
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const,integral_id]
      ring

end
end Microstates.CutRotation
