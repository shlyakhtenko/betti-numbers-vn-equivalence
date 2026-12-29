import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic

/-! # A recurrent schedule for dense range targets -/
namespace CStarAbsorption
open Filter
open scoped Topology

/-- For fixed i, the stages pairing i with j tend to infinity. -/
theorem pair_stages_tendsto (i : ℕ) : Tendsto (fun j => Nat.pair i j) atTop atTop :=
  tendsto_atTop_mono (fun j => Nat.right_le_pair i j) tendsto_id

theorem recurrentTargets_surjective {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompleteSpace X] (φ : X → Y) (hφ : Isometry φ)
    (z : ℕ → Y) (hz : DenseRange z) (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (hw : ∀ n, ∃ y, dist (φ y) (z (Nat.unpair n).1) ≤ e n) : Function.Surjective φ := by
  have hs : Set.range z ⊆ Set.range φ := by
    rintro _ ⟨i, rfl⟩
    choose y hy using fun j => hw (Nat.pair i j)
    have hlim : Tendsto (fun j => φ (y j)) atTop (𝓝 (z i)) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      exact squeeze_zero (fun _ => dist_nonneg)
        (fun j => by simpa only [Nat.unpair_pair] using hy j)
        (he.comp (pair_stages_tendsto i))
    exact hφ.isClosedEmbedding.isClosed_range.mem_of_tendsto hlim
      (Eventually.of_forall (fun j => ⟨y j, rfl⟩))
  intro y
  exact hφ.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr hs (hz y)

end CStarAbsorption
