import CStarAbsorption.BoundedDenseConvergence

/-! Uniformly bounded operator convergence can be checked on a total family. -/
namespace CStarAbsorption
open Filter
open scoped Topology

theorem boundedOperators_tendsto_zero_of_dense_span {H K I : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup K] [NormedSpace ℂ K]
    (s : Set H) (hs : Dense (Submodule.span ℂ s : Set H))
    (T : I → H →L[ℂ] K) (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ n, ‖T n‖ ≤ M)
    (l : Filter I) (h : ∀ x ∈ s, Tendsto (fun n => T n x) l (𝓝 0)) (x : H) :
    Tendsto (fun n => T n x) l (𝓝 0) := by
  have hd : DenseRange (fun y : Submodule.span ℂ s => (y : H)) := by
    have he : Set.range (fun y : Submodule.span ℂ s => (y : H)) =
        (Submodule.span ℂ s : Set H) := by
      ext y
      exact ⟨fun ⟨z, hz⟩ => hz ▸ z.property, fun hy => ⟨⟨y, hy⟩, rfl⟩⟩
    change Dense (Set.range _)
    rw [he]
    exact hs
  apply boundedOperators_tendsto_zero_of_denseRange _ hd T M hM hbound l ?_ x
  intro y
  have hp : ∀ z ∈ Submodule.span ℂ s, Tendsto (fun n => T n z) l (𝓝 0) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz => exact h z hz
    | zero => simpa only [map_zero] using (tendsto_const_nhds : Tendsto (fun _ : I => (0 : K)) l (𝓝 0))
    | add z w hz hw iz iw => simpa only [map_add, add_zero] using iz.add iw
    | smul c z hz iz => simpa only [map_smul, smul_zero] using iz.const_smul c
  exact hp y y.property

end CStarAbsorption
