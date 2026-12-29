import CStarAbsorption.IsometryDenseConvergence

/-! Pointwise convergence to zero of uniformly bounded operators from a dense orbit. -/
namespace CStarAbsorption
open Filter
open scoped Topology

theorem boundedOperators_tendsto_zero_of_denseRange {H K I A : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup K] [NormedSpace ℂ K]
    (d : A → H) (hd : DenseRange d) (T : I → H →L[ℂ] K)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ n, ‖T n‖ ≤ M) (l : Filter I)
    (h : ∀ a, Tendsto (fun n => T n (d a)) l (𝓝 0)) (x : H) :
    Tendsto (fun n => T n x) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hden : 0 < 2 * (M + 1) := by positivity
  obtain ⟨a, ha⟩ := hd.exists_dist_lt x (div_pos hε hden)
  have hdist : ‖x - d a‖ < ε / (2 * (M + 1)) := by
    simpa only [dist_eq_norm] using ha
  have hprod := (lt_div_iff₀ hden).mp hdist
  have he := Metric.tendsto_nhds.mp (h a) (ε / 2) (by positivity)
  filter_upwards [he] with n hn
  rw [dist_zero_right] at hn ⊢
  have hn1 : ‖T n (x - d a)‖ ≤ M * ‖x - d a‖ :=
    ((T n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hbound n) (norm_nonneg _))
  have hn2 := norm_add_le (T n (x - d a)) (T n (d a))
  rw [← map_add, sub_add_cancel] at hn2
  nlinarith [norm_nonneg (x - d a)]

end CStarAbsorption
