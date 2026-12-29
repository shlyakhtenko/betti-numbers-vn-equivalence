import Microstates.Vanishing

namespace Microstates.TreeDivergence
open Complementation FreeComplements Examples Coboundary Filter
open scoped Topology InnerProductSpace
variable {G F : Type} [Group G] [Fintype F] (f : F → G)
local notation "HF" => PiLp 2 (fun _ : F => GroupHilbert G)

theorem orthogonal (h : Vanishes G) (w : HF)
    (hw : ∀ x, ⟪boundary (FreeGroup.lift f) (groupDelta x), w⟫_ℂ = 0)
    (b : G → GroupHilbert G) (hb : IsRegularCocycle b) :
    ⟪(WithLp.toLp 2 (fun i => b (f i)) : HF), w⟫_ℂ = 0 := by
  let D := boundary (FreeGroup.lift f)
  have h0 : ContinuousLinearMap.adjoint D w = 0 := by
    apply lp.ext
    funext x
    rw [← groupDelta_inner, ContinuousLinearMap.adjoint_inner_right]
    exact hw x
  let z : HF := WithLp.toLp 2 (fun i => b (f i))
  choose ξ hξ using fun n : ℕ => h b hb (Set.range f) (Set.finite_range f)
    (1 / ((n : ℝ) + 1)) (by positivity)
  have ht : Tendsto (fun n => (D (ξ n)).ofLp) atTop (𝓝 z.ofLp) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    change dist (boundary (FreeGroup.lift f) (ξ n) i) (b (f i)) ≤ _
    rw [dist_comm,dist_eq_norm,boundary_apply,FreeGroup.lift_apply_of]
    exact (hξ n (f i) (Set.mem_range_self i)).le
  have ht' : Tendsto (fun n => D (ξ n)) atTop (𝓝 z) :=
    ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : F => GroupHilbert G)).symm.continuous.tendsto
      z.ofLp).comp ht
  exact tendsto_nhds_unique (ht'.inner (𝕜 := ℂ) (tendsto_const_nhds (x := w)))
    (tendsto_const_nhds.congr fun n => by
      rw [← ContinuousLinearMap.adjoint_inner_right,h0,inner_zero_right])

theorem zero (h : Vanishes G) (w : HF)
    (hw : ∀ x, ⟪boundary (FreeGroup.lift f) (groupDelta x), w⟫_ℂ = 0)
    (b : G → GroupHilbert G) (hb : IsRegularCocycle b)
    (he : ∀ i x, w i x = 0 ∨ b (f i) x = w i x) : w = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [← orthogonal f h w hw b hb, PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro x
  change ⟪w i x,w i x⟫_ℂ = ⟪b (f i) x,w i x⟫_ℂ
  rcases he i x with h|h <;> simp [h]

end Microstates.TreeDivergence
