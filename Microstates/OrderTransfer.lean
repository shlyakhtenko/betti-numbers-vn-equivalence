import Microstates.Laplacian
import Microstates.CyclicModel

/-! Testing a maximal order inequality on arbitrary complex Hilbert spaces. -/
namespace Microstates.OrderTransfer
open Maximal Laplacian
open scoped InnerProductSpace Microstates.ProductOrder
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000
variable {G : Type*} [Group G] {μ : G → ℝ} {F : Finset G} {K : ℝ}

/-- Matrix coefficients of the maximal inequality. -/
theorem coord_le (hs : Summable μ) (h : weighted μ ≤ K • generators F)
    (i : Rep G) (x : i.H) :
    (∑' g, μ g * ‖i.ρ g x - x‖ ^ 2) ≤ K * ∑ g ∈ F, ‖i.ρ g x - x‖ ^ 2 := by
  have he := Maximal.le_iff.mp h i
  rw [eval_fin, ← (eval_sum i hs).tsum_eq] at he
  have hp := ((ContinuousLinearMap.le_def _ _).mp he).re_inner_nonneg_right x
  let W := fun g => (i.ρ g : Op i)
  have hw : ∀ g x, W g x = i.ρ g x := fun _ _ => rfl
  rw [← VectorOrder.form_apply, map_sub, VectorOrder.form_finite i.ρ W hw,
    VectorOrder.form_series i.ρ W hw μ (eval_sum i hs).summable, ← Complex.ofReal_sub] at hp
  exact sub_nonneg.mp hp

/-- The action may live in a larger universe than the group. -/
theorem vector_le (hs : Summable μ) (h : weighted μ ≤ K • generators F)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : G →* H ≃ₗᵢ[ℂ] H) (x : H) :
    (∑' g, μ g * ‖ρ g x - x‖ ^ 2) ≤ K * ∑ g ∈ F, ‖ρ g x - x‖ ^ 2 := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨E,norm,ips,complete,π,y,hn,_,he⟩ := CyclicModel.exists_coefficients ρ x
  haveI : Nontrivial E := ⟨y,0, by
    intro h
    rw [h, norm_zero] at hn
    exact hx (norm_eq_zero.mp hn.symm)⟩
  let i : Rep G := { H := E, ρ := π }
  simp_rw [← he]
  exact coord_le hs h i y

end Microstates.OrderTransfer
