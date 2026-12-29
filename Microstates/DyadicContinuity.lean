import Microstates.DyadicMesh
import Mathlib.Topology.UniformSpace.UniformApproximation
import Microstates.DyadicTrace

namespace Microstates.DyadicContinuity
open Set Filter NormedSpace DyadicMesh SplitRefinement
open scoped Topology
noncomputable section

theorem approx {E : Type*} [MetricSpace E] (f : ℝ → E) (F : ℕ → ℝ → E)
    (s : Set ℝ) (r : ℕ → ℝ → ℝ)
    (hc : ∀ n, ContinuousOn (F n) s) (hr : ∀ n, Continuous (r n))
    (hz : ∀ x, Tendsto (fun n => r n x) atTop (𝓝 0))
    (he : ∀ n x, x ∈ s → dist (F n x) (f x) ≤ r n x) :
    ContinuousOn f s := by
  intro x hx
  apply continuousWithinAt_of_locally_uniform_approx_of_continuousWithinAt hx
  intro u hu
  obtain ⟨ε,hε,hu⟩ := Metric.mem_uniformity_dist.mp hu
  obtain ⟨n,hn⟩ := ((hz x).eventually (gt_mem_nhds hε)).exists
  refine ⟨s ∩ {y | r n y < ε},inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds ((hr n).continuousAt (gt_mem_nhds hn))),
    F n,hc n x hx,?_⟩
  intro y hy
  apply hu
  exact (dist_comm _ _).trans_lt ((he n y hy.1).trans_lt hy.2)

theorem path {A : Type*} [NormedAddCommGroup A] (P : ℝ → A) (K : ℝ)
    (h : ∀ a b : ℝ, 0 ≤ a → a < b → ‖P b - P a‖ ≤ Real.sqrt (b-a)*K) :
    ContinuousOn P (Ici 0) := by
  intro a ha
  apply tendsto_iff_dist_tendsto_zero.mpr
  have e : Tendsto (fun b : ℝ => Real.sqrt (dist b a)*K) (𝓝[Ici 0] a) (𝓝 0) := by
    simpa using (((continuous_id.dist (continuous_const (y := a))).sqrt.mul
      (continuous_const (y := K))).continuousWithinAt (x := a) (s := Ici 0)).tendsto
  apply squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) _ e
  filter_upwards [self_mem_nhdsWithin] with b hb
  rcases lt_trichotomy a b with lt|rfl|lt
  · rw [dist_eq_norm,Real.dist_eq,abs_of_pos (sub_pos.mpr lt)]
    exact h a b ha lt
  · simp
  rw [dist_comm,dist_eq_norm,dist_comm b,Real.dist_eq,abs_of_pos (sub_pos.mpr lt)]
  exact h b a hb lt

theorem continuous {A : Type} [CStarAlgebra A] (P : ℝ → A)
    (hp : ContinuousOn P (Ici 0)) (n : ℕ) : ContinuousOn (fun t => run P t n) (Ici 0) := by
  letI : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have e (j : ℕ) : ContinuousOn (fun t => P (mesh t n j)) (Ici 0) := by
    apply hp.comp (f := fun t => mesh t n j) (by unfold mesh; fun_prop)
    intro t ht
    change 0 ≤ t at ht
    change 0 ≤ mesh t n j
    unfold mesh
    positivity
  suffices ∀ k, ContinuousOn (fun t => product (fun i => exp (inc P t n i)) k) (Ici 0) from this _
  intro k
  induction k with
  | zero => exact continuousOn_const
  | succ k ih =>
    exact (exp_continuous.comp_continuousOn (((e (k+1)).sub (e k)).const_smul Complex.I)).mul ih

end
end Microstates.DyadicContinuity
