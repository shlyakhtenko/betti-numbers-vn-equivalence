import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Passage to the limit in Lemma 5.3

Assume the finite tests in (5.1) have been scheduled. The metric estimates are separate
from the group argument so that they apply both to unitaries and to group ring
approximants. No injectivity of the connecting maps is required.
-/

open Filter
open scoped Topology

namespace Microstates.Intertwining

section Metric

variable {M : Type*} [MetricSpace M] [CompleteSpace M]

/-- Once a trajectory is included in all the tests, its remaining motion is bounded
by the tail of the dyadic series. Values before the first test are irrelevant. -/
theorem limit_of_steps (u : ℕ → M) (k : ℕ)
    (step : ∀ n ≥ k, dist (u n) (u (n + 1)) ≤ (1 / 2 : ℝ) ^ n) :
    ∃ y, Tendsto u atTop (𝓝 y) ∧ dist (u k) y ≤ 2 * (1 / 2 : ℝ) ^ k := by
  let v := fun n : ℕ ↦ u (n + k)
  have h : ∀ n, dist (v n) (v (n + 1)) ≤ (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ n := by
    intro n
    dsimp [v]
    rw [Nat.add_right_comm n 1 k, ← pow_add, Nat.add_comm k n]
    exact step _ (Nat.le_add_left _ _)
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric _ _ one_half_lt_one h)
  refine ⟨y, (tendsto_add_atTop_iff_nat k).mp hy, ?_⟩
  have hdist := dist_le_of_le_geometric_of_tendsto₀ _ _ one_half_lt_one h hy
  dsimp [v] at hdist
  rw [zero_add, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, div_div_eq_mul_div, div_one,
    mul_comm] at hdist
  exact hdist

/-- If the stage-`n` approximant starts within the dyadic tolerance of `b`,
then its limit lies within three times that tolerance. -/
theorem dist_target_of_steps {u : ℕ → M} {n : ℕ} {b y : M}
    (start : dist b (u n) ≤ (1 / 2 : ℝ) ^ n)
    (step : ∀ k ≥ n, dist (u k) (u (k + 1)) ≤ (1 / 2 : ℝ) ^ k)
    (hy : Tendsto u atTop (𝓝 y)) :
    dist b y ≤ 3 * (1 / 2 : ℝ) ^ n := by
  obtain ⟨z, hz, hdist⟩ := limit_of_steps u n step
  have hzy := tendsto_nhds_unique hz hy
  subst z
  linarith [dist_triangle b (u n) y]

/-- The limit images of the approximants indexed by `j ≤ n` suffice to cover the
closure of the dense test sequence, e.g. the entire unit ball in the paper. -/
theorem dense_targets (b : ℕ → M) (S : Set M)
    (approx : ∀ n j : ℕ, j ≤ n → ∃ (u : ℕ → M) (y : M), y ∈ S ∧
      dist (b j) (u n) ≤ (1 / 2 : ℝ) ^ n ∧
      (∀ k ≥ n, dist (u k) (u (k + 1)) ≤ (1 / 2 : ℝ) ^ k) ∧ Tendsto u atTop (𝓝 y)) :
    closure (Set.range b) ⊆ closure S := by
  refine closure_minimal ?_ isClosed_closure
  rintro _ ⟨j, rfl⟩
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  have hsmall : Tendsto (fun n : ℕ => 3 * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) one_half_lt_one).const_mul 3
  obtain ⟨n, hj, hn⟩ :=
    ((eventually_ge_atTop j).and (hsmall.eventually (gt_mem_nhds hε))).exists
  obtain ⟨u, y, hy, hs, hstep, hlim⟩ := approx n j hj
  exact ⟨y, hy, (dist_target_of_steps hs hstep hlim).trans_lt hn⟩

end Metric

section Group

variable {G : ℕ → Type*} [∀ i, Group (G i)]
variable (ρ : ∀ i j, i ≤ j → G i →* G j) [DirectedSystem G (ρ · · ·)]
variable {U : Type*} [Group U] [MetricSpace U]
variable (π : ∀ n, G n →* U)

/-- The sequence representing `g` from stage `i` onward, padded by identities. -/
def trajectory (i : ℕ) (g : G i) (n : ℕ) : U :=
  if h : i ≤ n then π n (ρ i n h g) else 1

/-- Pointwise convergence suffices for descent to the direct limit. -/
theorem of_convergence [ContinuousMul U]
    (conv : ∀ i (g : G i), ∃ y, Tendsto (trajectory ρ π i g) atTop (𝓝 y)) :
    ∃ Φ : DirectLimit G ρ →* U, ∀ i (g : G i),
      Tendsto (trajectory ρ π i g) atTop (𝓝 (Φ ⟦⟨i, g⟩⟧)) := by
  choose L hL using conv
  have compat : ∀ i j h g, L i g = L j (ρ i j h g) := by
    intro i j h g
    refine tendsto_nhds_unique_of_eventuallyEq (hL i g) (hL j _) ?_
    filter_upwards [eventually_ge_atTop j] with n hn
    simp only [trajectory, dif_pos (h.trans hn), dif_pos hn, DirectedSystem.map_map']
  let f := DirectLimit.lift ρ L compat
  have hone : f 1 = 1 := by
    rw [DirectLimit.one_def (f := ρ) 0]
    change L 0 1 = 1
    refine tendsto_nhds_unique_of_eventuallyEq (hL 0 1) tendsto_const_nhds ?_
    exact Eventually.of_forall fun n => by simp [trajectory]
  have hmul : ∀ x y, f (x * y) = f x * f y := by
    refine DirectLimit.induction₂ ρ ?_
    intro i x y
    rw [DirectLimit.mul_def]
    change L i (x * y) = L i x * L i y
    refine tendsto_nhds_unique_of_eventuallyEq (hL i _) ((hL i x).mul (hL i y)) ?_
    filter_upwards [eventually_ge_atTop i] with n hn
    simp [trajectory, hn]
  exact ⟨⟨⟨f, hone⟩, hmul⟩, hL⟩

/-- Limits of the trajectories define a representation on the direct limit. -/
theorem limit_representation [CompleteSpace U] [ContinuousMul U]
    (step : ∀ i (g : G i), ∀ᶠ n in atTop,
      dist (trajectory ρ π i g n) (trajectory ρ π i g (n + 1)) ≤ (1 / 2 : ℝ) ^ n) :
    ∃ Φ : DirectLimit G ρ →* U, ∀ i (g : G i),
      Tendsto (trajectory ρ π i g) atTop (𝓝 (Φ ⟦⟨i, g⟩⟧)) := by
  have conv : ∀ i (g : G i), ∃ y, Tendsto (trajectory ρ π i g) atTop (𝓝 y) := by
    intro i g
    obtain ⟨k, hk⟩ := eventually_atTop.mp (step i g)
    obtain ⟨y, hy, _⟩ := limit_of_steps _ k hk
    exact ⟨y, hy⟩
  exact of_convergence ρ π conv

open scoped Classical in
/-- The trace of a limit unitary is the identity indicator, including when a
nontrivial element of a stage is killed by a subsequent connecting map. -/
theorem limit_trace {R : Type*} [Zero R] [One R] [TopologicalSpace R] [T2Space R]
    (tr : U → R) (htr : Continuous tr)
    (stage : ∀ i (g : G i), tr (π i g) = if g = 1 then 1 else 0)
    (Φ : DirectLimit G ρ →* U)
    (conv : ∀ i (g : G i), Tendsto (trajectory ρ π i g) atTop (𝓝 (Φ ⟦⟨i, g⟩⟧)))
    (x : DirectLimit G ρ) : tr (Φ x) = if x = 1 then 1 else 0 := by
  refine DirectLimit.induction ρ ?_ x
  intro i g
  refine tendsto_nhds_unique_of_eventuallyEq ((htr.tendsto _).comp (conv i g))
    tendsto_const_nhds ?_
  by_cases hx : (⟦⟨i, g⟩⟧ : DirectLimit G ρ) = 1
  · obtain ⟨m, h, hm⟩ := (DirectLimit.exists_eq_one (f := ρ) ⟨i, g⟩).mp hx
    change i ≤ m at h
    change ρ i m h g = 1 at hm
    filter_upwards [eventually_ge_atTop m] with n hn
    have hg : ρ i n (h.trans hn) g = 1 := by
      rw [← DirectedSystem.map_map' ρ h hn, hm, map_one]
    simp only [Function.comp_apply, trajectory, dif_pos (h.trans hn), stage, if_pos hg, if_pos hx]
  · filter_upwards [eventually_ge_atTop i] with n hn
    have hg : ρ i n hn g ≠ 1 :=
      fun he => hx ((DirectLimit.exists_eq_one (f := ρ) ⟨i, g⟩).mpr ⟨n, hn, he⟩)
    simp only [Function.comp_apply, trajectory, dif_pos hn, stage, if_neg hg, if_neg hx]

open scoped Classical in
/-- The group part of Lemma 5.3 after the tests are chosen. It suffices to
track a continuous scalar observable, for example the real part of the trace. -/
theorem faithful_limit [CompleteSpace U] [ContinuousMul U]
    {R : Type*} [Zero R] [One R] [NeZero (1 : R)] [TopologicalSpace R] [T2Space R]
    (tr : U → R) (htr : Continuous tr)
    (stage : ∀ i (g : G i), tr (π i g) = if g = 1 then 1 else 0)
    (step : ∀ i (g : G i), ∀ᶠ n in atTop,
      dist (trajectory ρ π i g n) (trajectory ρ π i g (n + 1)) ≤ (1 / 2 : ℝ) ^ n) :
    ∃ Φ : DirectLimit G ρ →* U, Function.Injective Φ ∧
      (∀ x, tr (Φ x) = if x = 1 then 1 else 0) ∧
      ∀ i (g : G i), Tendsto (trajectory ρ π i g) atTop (𝓝 (Φ ⟦⟨i, g⟩⟧)) := by
  obtain ⟨Φ, hΦ⟩ := limit_representation ρ π step
  have h := limit_trace ρ π tr htr stage Φ hΦ
  refine ⟨Φ, (injective_iff_map_eq_one Φ).mpr ?_, h, hΦ⟩
  intro x hx
  by_contra hne
  have he : tr (Φ 1) = 1 := by rw [h 1, if_pos rfl]
  have hx' := h x
  rw [if_neg hne, hx, ← map_one Φ, he] at hx'
  exact NeZero.ne (1 : R) hx'

end Group

end Microstates.Intertwining
