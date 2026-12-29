import CStarAbsorption.PositiveOperatorEstimate

/-! Vector convergence of uniformly bounded monotone operator nets. -/
namespace CStarAbsorption
open Filter
open scoped Topology

theorem monotone_operator_vector_cauchy {H I : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I]
    (T : I → H →L[ℂ] H) (hmono : Monotone T)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ i, ‖T i‖ ≤ M) (ξ : H) :
    Cauchy (Filter.map (fun i => T i ξ) atTop) := by
  let q : I → ℝ := fun i => (inner ℂ (T i ξ) ξ).re
  let L : ℝ := ⨆ i, q i
  have hq : Tendsto q atTop (𝓝 L) :=
    monotone_operator_quadraticForm_tendsto T hmono M hbound ξ
  apply Metric.cauchy_iff.mpr
  refine ⟨inferInstance, ?_⟩
  intro ε hε
  let δ : ℝ := ε ^ 2 / (16 * (M + 1))
  have hden : 0 < 16 * (M + 1) := by positivity
  have hδ : 0 < δ := div_pos (sq_pos_of_pos hε) hden
  have hδeq : δ * (16 * (M + 1)) = ε ^ 2 := div_mul_cancel₀ _ (ne_of_gt hden)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hq δ hδ)
  have hc {i k : I} (hi : N ≤ i) (hik : i ≤ k) : ‖T k ξ - T i ξ‖ < ε / 2 := by
    have hiq := hN i hi
    have hkq := hN k (hi.trans hik)
    rw [Real.dist_eq] at hiq hkq
    have hdiff : q k - q i < 2 * δ := by
      have h1 := (abs_lt.mp hiq).1
      have h2 := (abs_lt.mp hkq).2
      linarith
    have hb := monotone_operator_vector_difference_sq_le T hmono M hbound hik ξ
    change ‖T k ξ - T i ξ‖ ^ 2 ≤ 2 * M * (q k - q i) at hb
    have hm := mul_le_mul_of_nonneg_left hdiff.le (show 0 ≤ 2 * M by positivity)
    nlinarith [norm_nonneg (T k ξ - T i ξ)]
  refine ⟨(fun i => T i ξ) '' Set.Ici N, ?_, ?_⟩
  · change {i | T i ξ ∈ (fun i => T i ξ) '' Set.Ici N} ∈ atTop
    exact (eventually_ge_atTop N).mono fun i hi => ⟨i, hi, rfl⟩
  · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    have hi' := hc hi hik
    have hj' := hc hj hjk
    have ht := dist_triangle (T i ξ) (T k ξ) (T j ξ)
    simp only [dist_eq_norm] at ht ⊢
    rw [norm_sub_rev (T i ξ) (T k ξ)] at ht
    linarith

theorem monotone_operator_vector_exists_limit {H I : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I]
    (T : I → H →L[ℂ] H) (hmono : Monotone T)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ i, ‖T i‖ ≤ M) (ξ : H) :
    ∃ η, Tendsto (fun i => T i ξ) atTop (𝓝 η) :=
  cauchy_map_iff_exists_tendsto.mp (monotone_operator_vector_cauchy T hmono M hM hbound ξ)

end CStarAbsorption
