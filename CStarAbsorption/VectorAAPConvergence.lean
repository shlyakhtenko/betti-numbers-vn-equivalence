import CStarAbsorption.VectorAAPRecursion
import CStarAbsorption.ApproximationConvergence
import CStarAbsorption.ApproximationLimit

/-! Summable controls yield vector limits and operator-norm unitary limits. -/
namespace CStarAbsorption
open Filter
open scoped Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H} {Ω : H} {N Q E : StarSubalgebra ℂ (H →L[ℂ] H)}

theorem vectorApproximationSequence_control_limit
    (s : ℕ → VectorApproximationStage M Ω N Q E) (a z : ℕ → M.toStarSubalgebra)
    (d k : ℕ → ℝ)
    (hs : ∀ n, VectorApproximationTransition (s n) (s (n + 1)) (a n) (z n) (d n) (k n))
    (hd : Summable d) (j : ℕ) (b : M.toStarSubalgebra) (hb : b ∈ (s j).control) :
    ∃ y : H, Tendsto (fun n => ((s n).map b).val Ω) atTop (𝓝 y) := by
  apply converges_of_eventual_summable_steps _ d hd j
  intro n hn
  have hbn := vectorApproximationSequence_control_mono s a z d k hs hn hb
  have h := (hs n).2.2.1 b (Set.mem_insert_of_mem _ hbn)
  simpa only [dist_eq_norm, ContinuousLinearMap.sub_apply, norm_sub_rev] using h.le

theorem vectorApproximationSequence_unitary_limit
    (s : ℕ → VectorApproximationStage M Ω N Q E) (a z : ℕ → M.toStarSubalgebra)
    (d k : ℕ → ℝ)
    (hs : ∀ n, VectorApproximationTransition (s n) (s (n + 1)) (a n) (z n) (d n) (k n))
    (hk : Summable k) :
    ∃ U : M.toStarSubalgebra, Tendsto (fun n => (s n).unitary) atTop (𝓝 U) ∧
      star U * U = 1 ∧ U * star U = 1 ∧ ‖U - (s 0).unitary‖ ≤ ∑' n, k n := by
  letI := vonNeumann_norm_isClosed M
  have hstep (n : ℕ) (_ : 0 ≤ n) :
      dist (s n).unitary (s (n + 1)).unitary ≤ k n := by
    simpa only [dist_eq_norm, norm_sub_rev] using (hs n).2.2.2.1.le
  obtain ⟨U, hU⟩ := converges_of_eventual_summable_steps (fun n => (s n).unitary) k hk 0 hstep
  obtain ⟨hUl, hUr⟩ := unitary_of_tendsto atTop (fun n => (s n).unitary) U hU
    (fun n => (s n).unitary_left) (fun n => (s n).unitary_right)
  refine ⟨U, hU, hUl, hUr, ?_⟩
  simpa only [dist_eq_norm, norm_sub_rev, Nat.zero_add] using
    limit_dist_le_summable_tail (fun n => (s n).unitary) k hk 0 hstep U hU

end CStarAbsorption
