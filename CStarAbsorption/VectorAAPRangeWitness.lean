import CStarAbsorption.VectorAAPConvergence
import CStarAbsorption.RecurrentTargetDensity

/-! Retained range witnesses survive the vector-L2 limit. -/
namespace CStarAbsorption
open Filter
open scoped Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H} {Ω : H} {N Q E : StarSubalgebra ℂ (H →L[ℂ] H)}

theorem vectorApproximationSequence_control_tail
    (s : ℕ → VectorApproximationStage M Ω N Q E) (a z : ℕ → M.toStarSubalgebra)
    (d k : ℕ → ℝ) (hd : Summable d)
    (hs : ∀ n, VectorApproximationTransition (s n) (s (n + 1)) (a n) (z n) (d n) (k n))
    (b : M.toStarSubalgebra) (y : H)
    (hy : Tendsto (fun n => ((s n).map b).val Ω) atTop (𝓝 y))
    (j : ℕ) (hb : b ∈ (s j).control) :
    dist y (((s j).map b).val Ω) ≤ ∑' l, d (j + l) := by
  rw [dist_comm]
  apply limit_dist_le_summable_tail _ d hd j _ y hy
  intro n hn
  have hbn := vectorApproximationSequence_control_mono s a z d k hs hn hb
  simpa only [dist_eq_norm, ContinuousLinearMap.sub_apply, norm_sub_rev] using
    ((hs n).2.2.1 b (Set.mem_insert_of_mem _ hbn)).le

theorem vectorApproximationSequence_limit_witness
    (s : ℕ → VectorApproximationStage M Ω N Q E) (a z : ℕ → M.toStarSubalgebra)
    (d k : ℕ → ℝ) (hd : Summable d)
    (hs : ∀ n, VectorApproximationTransition (s n) (s (n + 1)) (a n) (z n) (d n) (k n))
    (f : {b : M.toStarSubalgebra // b.val ∈ N} → H)
    (hf : ∀ b, Tendsto (fun n => ((s n).map b.val).val Ω) atTop (𝓝 (f b)))
    (n : ℕ) : ∃ b, dist (f b) ((z n).val Ω) ≤ (∑' j, d (n + 1 + j)) + d n := by
  obtain ⟨b, hb, hc, he⟩ := (hs n).2.2.2.2
  refine ⟨⟨b, hb⟩, ?_⟩
  have ht := vectorApproximationSequence_control_tail s a z d k hd hs b (f ⟨b, hb⟩)
    (hf ⟨b, hb⟩) (n + 1) hc
  have he' : dist (((s (n + 1)).map b).val Ω) ((z n).val Ω) < d n := by
    simpa only [dist_eq_norm, ContinuousLinearMap.sub_apply] using he
  exact (dist_triangle _ (((s (n + 1)).map b).val Ω) _).trans (add_le_add ht he'.le)

theorem vectorApproximationSequence_target_mem_closure
    (s : ℕ → VectorApproximationStage M Ω N Q E) (a z : ℕ → M.toStarSubalgebra)
    (d k : ℕ → ℝ) (hd : Summable d)
    (hs : ∀ n, VectorApproximationTransition (s n) (s (n + 1)) (a n)
      (z (Nat.unpair n).1) (d n) (k n))
    (f : {b : M.toStarSubalgebra // b.val ∈ N} → H)
    (hf : ∀ b, Tendsto (fun n => ((s n).map b.val).val Ω) atTop (𝓝 (f b)))
    (i : ℕ) : (z i).val Ω ∈ closure (Set.range f) := by
  apply recurrentTargets_mem_closure f (fun i => (z i).val Ω)
    (fun n => (∑' j, d (n + 1 + j)) + d n) _ _ i
  · have ht := (tendsto_sum_nat_add d).comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, Nat.add_comm, zero_add] using ht.add hd.tendsto_atTop_zero
  · exact vectorApproximationSequence_limit_witness s a (fun n => z (Nat.unpair n).1)
      d k hd hs f hf

theorem vectorApproximationSequence_denseRange
    (s : ℕ → VectorApproximationStage M Ω N Q E) (a z : ℕ → M.toStarSubalgebra)
    (hz : DenseRange (fun i => (z i).val Ω)) (d k : ℕ → ℝ) (hd : Summable d)
    (hs : ∀ n, VectorApproximationTransition (s n) (s (n + 1)) (a n)
      (z (Nat.unpair n).1) (d n) (k n))
    (f : {b : M.toStarSubalgebra // b.val ∈ N} → H)
    (hf : ∀ b, Tendsto (fun n => ((s n).map b.val).val Ω) atTop (𝓝 (f b))) :
    DenseRange f := by
  have hsub : Set.range (fun i => (z i).val Ω) ⊆ closure (Set.range f) := by
    rintro _ ⟨i, rfl⟩
    exact vectorApproximationSequence_target_mem_closure s a z d k hd hs f hf i
  intro y
  exact isClosed_closure.closure_subset_iff.mpr hsub (hz y)

end CStarAbsorption
