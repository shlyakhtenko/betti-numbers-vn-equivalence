import CStarAbsorption.RecurrentTargets

/-! Recurrent witnesses yield dense range without assuming range closedness. -/
namespace CStarAbsorption
open Filter
open scoped Topology

theorem recurrentTargets_mem_closure {X Y : Type*} [MetricSpace Y]
    (f : X → Y) (z : ℕ → Y) (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (hw : ∀ n, ∃ x, dist (f x) (z (Nat.unpair n).1) ≤ e n) (i : ℕ) :
    z i ∈ closure (Set.range f) := by
  choose x hx using fun j => hw (Nat.pair i j)
  have hlim : Tendsto (fun j => f (x j)) atTop (𝓝 (z i)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun j => by simpa only [Nat.unpair_pair] using hx j)
      (he.comp (pair_stages_tendsto i))
  exact isClosed_closure.mem_of_tendsto hlim
    (Eventually.of_forall (fun j => subset_closure (Set.mem_range_self (x j))))

end CStarAbsorption
