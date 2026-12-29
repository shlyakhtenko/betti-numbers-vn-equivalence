import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Tactic.Linarith

/-!
# Strong limits of contractions

For bounded operators, Cauchy convergence on the vectors of a total set is sufficient
for strong convergence. The order bounds used for the matrices in Section 2 persist
in this limit.
-/

namespace Microstates.StrongLimit

open Filter hiding map_smul
open scoped Topology ComplexOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (T : ℕ → H →L[ℂ] H)

section Convergence

variable [CompleteSpace H]

theorem cauchy_on_span (s : Set H) (h : ∀ v ∈ s, CauchySeq (fun n => T n v))
    {v : H} (hv : v ∈ Submodule.span ℂ s) : CauchySeq (fun n => T n v) := by
  induction hv using Submodule.span_induction with
  | mem w hw => exact h w hw
  | zero => simpa only [map_zero] using (cauchySeq_const (β := ℕ) (0 : H))
  | add x y _ _ hx hy =>
    simp only [map_add]
    exact hx.add hy
  | smul a x _ hx =>
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hx
    simp only [map_smul]
    exact (tendsto_const_nhds.smul hz).cauchySeq

/-- Approximation by the linear span uses the same error bound for all n. -/
theorem cauchy_all (hT : ∀ n, ‖T n‖ ≤ 1) (s : Set H)
    (hs : Dense (Submodule.span ℂ s : Set H)) (h : ∀ v ∈ s, CauchySeq (fun n => T n v))
    (v : H) : CauchySeq (fun n => T n v) := by
  have hdist (n : ℕ) (x y : H) : dist (T n x) (T n y) ≤ dist x y := by
    rw [dist_eq_norm, ← map_sub, dist_eq_norm]
    simpa only [one_mul] using (T n).le_of_opNorm_le (hT n) (x - y)
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  have hthird : 0 < ε / 3 := by positivity
  obtain ⟨w, hw, hw'⟩ := Metric.dense_iff.mp hs v (ε / 3) hthird
  have hwv : dist w v < ε / 3 := hw
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (cauchy_on_span T s h hw') (ε / 3) hthird
  refine ⟨N, fun m hm n hn => ?_⟩
  calc
    dist (T m v) (T n v) ≤ dist (T m v) (T m w) + dist (T m w) (T n w) +
        dist (T n w) (T n v) := dist_triangle4 _ _ _ _
    _ ≤ dist v w + dist (T m w) (T n w) + dist w v :=
      add_le_add (add_le_add_left (hdist m v w) _) (hdist n w v)
    _ < ε := by
      rw [dist_comm v w]
      linarith [hN m hm n hn]

/-- A uniformly contractive sequence converges strongly if it is pointwise Cauchy
on a total set. -/
theorem exists_limit (hT : ∀ n, ‖T n‖ ≤ 1) (s : Set H)
    (hs : Dense (Submodule.span ℂ s : Set H)) (h : ∀ v ∈ s, CauchySeq (fun n => T n v)) :
    ∃ A : H →L[ℂ] H, ∀ v, Tendsto (fun n => T n v) atTop (𝓝 (A v)) := by
  choose f hf using fun v => cauchySeq_tendsto_of_complete (cauchy_all T hT s hs h v)
  have hb : Bornology.IsBounded (Set.range T) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hT n
  exact ⟨ContinuousLinearMap.ofTendstoOfBoundedRange f T (tendsto_pi_nhds.mpr hf) hb, hf⟩

end Convergence

/-- Positivity is closed for pointwise convergence on the Hilbert space. -/
theorem positive_limit {A : H →L[ℂ] H}
    (h : ∀ v, Tendsto (fun n => T n v) atTop (𝓝 (A v)))
    (hp : ∀ n, (T n).IsPositive) : A.IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  constructor
  · intro x y
    have hl := (h x).inner (𝕜 := ℂ) (tendsto_const_nhds (x := y))
    have hr := (tendsto_const_nhds (x := x)).inner (𝕜 := ℂ) (h y)
    exact tendsto_nhds_unique_of_eventuallyEq hl hr
      (Eventually.of_forall fun n => (hp n).isSymmetric x y)
  · intro x
    exact ge_of_tendsto ((h x).inner (tendsto_const_nhds (x := x)))
      (Eventually.of_forall fun n => (hp n).inner_nonneg_left x)

/-- No norm bound is required to pass the two order bounds to a strong limit. -/
theorem order_limit {A : H →L[ℂ] H}
    (h : ∀ v, Tendsto (fun n => T n v) atTop (𝓝 (A v))) (P : H →L[ℂ] H)
    (hb : ∀ n, 0 ≤ T n ∧ T n ≤ P) : 0 ≤ A ∧ A ≤ P := by
  constructor
  · exact (ContinuousLinearMap.nonneg_iff_isPositive A).mpr
      (positive_limit T h fun n => (ContinuousLinearMap.nonneg_iff_isPositive _).mp (hb n).1)
  · exact (ContinuousLinearMap.le_def A P).mpr
      (positive_limit (fun n => P - T n) (fun v => tendsto_const_nhds.sub (h v))
        fun n => (ContinuousLinearMap.le_def _ _).mp (hb n).2)

end Microstates.StrongLimit
