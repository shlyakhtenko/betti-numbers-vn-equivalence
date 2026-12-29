import CStarAbsorption.TraceIsomorphismExtension

/-! # Pointwise convergence of isometries from a dense set -/
namespace CStarAbsorption
open Filter
open scoped Topology

theorem isometry_tendsto_of_denseRange {H K I A : Type*}
    [PseudoMetricSpace H] [PseudoMetricSpace K]
    (d : A → H) (hd : DenseRange d) (u : I → H → K) (J : H → K)
    (hu : ∀ n, Isometry (u n)) (hJ : Isometry J) (l : Filter I)
    (h : ∀ a, Tendsto (fun n => u n (d a)) l (𝓝 (J (d a)))) (x : H) :
    Tendsto (fun n => u n x) l (𝓝 (J x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨a, ha⟩ := hd.exists_dist_lt x (show 0 < ε / 3 by linarith)
  have he := Metric.tendsto_nhds.mp (h a) (ε / 3) (by linarith)
  filter_upwards [he] with n hn
  calc
    dist (u n x) (J x) ≤ dist (u n x) (u n (d a)) +
        dist (u n (d a)) (J (d a)) + dist (J (d a)) (J x) := dist_triangle4 _ _ _ _
    _ = dist x (d a) + dist (u n (d a)) (J (d a)) + dist (d a) x := by
      rw [(hu n).dist_eq, hJ.dist_eq]
    _ < ε := by rw [dist_comm (d a) x]; linarith

end CStarAbsorption
