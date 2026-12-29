import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Tactic

/-! # Convergence from summable control on a dense set -/
namespace CStarAbsorption
open Filter
open scoped Topology
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompleteSpace Y]

/-- Control may begin after any finite initial segment. -/
theorem converges_of_eventual_summable_steps (f : ℕ → Y) (d : ℕ → ℝ)
    (hd : Summable d) (N : ℕ)
    (hstep : ∀ n, N ≤ n → dist (f n) (f (n + 1)) ≤ d n) :
    ∃ y, Tendsto f atTop (𝓝 y) := by
  have hc : CauchySeq (fun n => f (n + N)) :=
    cauchySeq_of_dist_le_of_summable (fun n => d (n + N))
      (fun n => by
        simpa only [Nat.succ_eq_add_one, Nat.add_right_comm] using
          hstep (n + N) (Nat.le_add_left N n))
      (hd.comp_injective (add_left_injective N))
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨y, (tendsto_add_atTop_iff_nat N).mp hy⟩

/-- Isometry makes convergence on a dense set sufficient for convergence everywhere. -/
theorem isometries_pointwise_converge_of_dense (f : ℕ → X → Y)
    (hf : ∀ n, Isometry (f n)) (S : Set X) (hS : Dense S)
    (hconv : ∀ x ∈ S, ∃ y, Tendsto (fun n => f n x) atTop (𝓝 y)) :
    ∀ x, ∃ y, Tendsto (fun n => f n x) atTop (𝓝 y) := by
  intro x
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨a, ha, hxa⟩ := hS.exists_dist_lt x (show 0 < ε / 3 by linarith)
  obtain ⟨y, hy⟩ := hconv a ha
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq (ε / 3) (by linarith)
  refine ⟨N, ?_⟩
  intro m hm n hn
  have hmid := hN m hm n hn
  have ht := dist_triangle (f m x) (f m a) (f n x)
  have hu := dist_triangle (f m a) (f n a) (f n x)
  rw [(hf m).dist_eq] at ht
  rw [(hf n).dist_eq, dist_comm a x] at hu
  linarith

omit [CompleteSpace Y] in
/-- The total movement of a protected witness is bounded by the remaining series. -/
theorem limit_dist_le_summable_tail (f : ℕ → Y) (d : ℕ → ℝ)
    (hd : Summable d) (N : ℕ)
    (hstep : ∀ n, N ≤ n → dist (f n) (f (n + 1)) ≤ d n)
    (y : Y) (hy : Tendsto f atTop (𝓝 y)) :
    dist (f N) y ≤ ∑' k, d (N + k) := by
  have hs : ∀ n, dist (f (n + N)) (f (n + 1 + N)) ≤ d (n + N) := by
    intro n
    simpa only [Nat.add_right_comm] using hstep (n + N) (Nat.le_add_left N n)
  have ht := dist_le_tsum_of_dist_le_of_tendsto₀ (fun n => d (n + N)) hs
    (hd.comp_injective (add_left_injective N)) ((tendsto_add_atTop_iff_nat N).mpr hy)
  simpa only [Nat.zero_add, Nat.add_comm] using ht

/-- The convergence hypothesis is reduced to countably many eventual step controls. -/
theorem isometries_converge_of_dense_summable_control (f : ℕ → X → Y)
    (hf : ∀ n, Isometry (f n)) (S : Set X) (hS : Dense S)
    (d : ℕ → ℝ) (hd : Summable d)
    (hstep : ∀ x ∈ S, ∃ N, ∀ n, N ≤ n → dist (f n x) (f (n + 1) x) ≤ d n) :
    ∀ x, ∃ y, Tendsto (fun n => f n x) atTop (𝓝 y) := by
  apply isometries_pointwise_converge_of_dense f hf S hS
  intro x hx
  obtain ⟨N, hN⟩ := hstep x hx
  exact converges_of_eventual_summable_steps (fun n => f n x) d hd N hN

end CStarAbsorption
