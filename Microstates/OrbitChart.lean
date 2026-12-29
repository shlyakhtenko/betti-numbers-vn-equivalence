import Microstates.Ellipsoid

namespace Microstates.OrbitChart
open Metric MeasureTheory Clouds
noncomputable section
variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Cover an event in local coordinates. The chart only has to be defined
on the event, and need not be measurable. -/
theorem bound (T : E →L[ℝ] E) (hd : LinearMap.det T.toLinearMap ≠ 0)
    {r R L K p : ℝ} (hr : 0 < r) (hR : 0 < R) (hL : 0 ≤ L)
    {s : Set Ω} {H F : Ω → E}
    (hf : ∀ ω ∈ s, ‖F ω‖ ≤ K)
    (ht : ∀ ω ∈ s, ‖T (F ω)‖ ≤ R*r)
    (hi : ∀ ω ∈ s, ∀ η ∈ s, dist (H ω) (H η) ≤ L * dist (F ω) (F η))
    (hb : ∀ z, μ.real {ω | dist (H ω) z ≤ L * (2*r)} ≤ p) :
    μ.real s ≤ |(LinearMap.det T.toLinearMap)⁻¹| *
      ((‖T‖ + 1) + 2*R) ^ Module.finrank ℝ E * p := by
  letI : ProperSpace E := FiniteDimensional.proper_real E
  have htot : TotallyBounded (F '' s) := by
    apply (isCompact_closedBall (0 : E) K).totallyBounded.subset
    rintro _ ⟨ω,hω,rfl⟩
    rw [mem_closedBall,dist_zero_right]
    exact hf ω hω
  obtain ⟨S,hS,hm⟩ := exists_largest htot hr
  have hcard : (S.card : ℝ) ≤ |(LinearMap.det T.toLinearMap)⁻¹| *
      ((‖T‖ + 1) + 2*R) ^ Module.finrank ℝ E := by
    apply Ellipsoid.packing T hd (r := r/2) (by positivity) (by positivity)
    · intro x hx y hy hne
      rw [show 2 * (r/2) = r by ring]
      exact le_of_not_gt fun h =>
        Set.disjoint_left.mp (hS.2 hx hy hne) (mem_ball_self hr) (mem_ball.mpr h)
    · intro x hx
      obtain ⟨ω,hω,rfl⟩ := hS.1 hx
      linarith [ht ω hω]
  have hex : ∀ x ∈ S, ∃ ω ∈ s, F ω = x := fun x hx => hS.1 hx
  choose η hη he using hex
  let B (x : S) := {ω | dist (H ω) (H (η x x.2)) ≤ L * (2*r)}
  have hsub : s ⊆ ⋃ x : S, B x := by
    intro ω hω
    obtain ⟨x,hx,hx'⟩ := covers htot hr hS hm (Set.mem_image_of_mem F hω)
    refine Set.mem_iUnion.mpr ⟨⟨x,hx⟩,(hi ω hω _ (hη x hx)).trans ?_⟩
    rw [he x hx]
    exact mul_le_mul_of_nonneg_left hx'.le hL
  have hp := measureReal_nonneg.trans (hb 0)
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
  apply (measureReal_iUnion_fintype_le B).trans
  refine (Finset.sum_le_sum (s := Finset.univ) (f := fun x : S => μ.real (B x))
    (g := fun _ => p) (fun x _ => hb (H (η x x.2)))).trans ?_
  simpa using mul_le_mul_of_nonneg_right hcard hp

end
end Microstates.OrbitChart
