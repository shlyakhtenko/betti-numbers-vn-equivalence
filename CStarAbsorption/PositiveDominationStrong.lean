import CStarAbsorption.AntitoneTraceStrong

/-! Small traces control positive contractions in the original concrete representation. -/
namespace CStarAbsorption
open Filter
open scoped Topology ComplexOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem positiveContraction_dominated_sq (T S : H →L[ℂ] H)
    (hpos : 0 ≤ T) (hbound : ‖T‖ ≤ 1) (hdom : T ≤ S + S) (ξ : H) :
    ‖T ξ‖ ^ 2 ≤ 2 * (inner ℂ (S ξ) ξ).re := by
  have hq : 0 ≤ (inner ℂ (T ξ) ξ).re := by
    simpa only [ContinuousLinearMap.zero_apply, inner_zero_left, Complex.zero_re] using
      operator_quadraticForm_mono 0 T hpos ξ
  have hb := (positiveOperator_norm_apply_sq_le T hpos ξ).trans
    (mul_le_mul_of_nonneg_right hbound hq)
  have hd := operator_quadraticForm_mono T (S + S) hdom ξ
  simp only [one_mul, ContinuousLinearMap.add_apply, inner_add_left, Complex.add_re] at hb hd
  linarith

theorem positiveContractions_dominated_strong_zero {I : Type*} (l : Filter I)
    (T S : I → H →L[ℂ] H) (hpos : ∀ i, 0 ≤ T i) (hbound : ∀ i, ‖T i‖ ≤ 1)
    (hdom : ∀ i, T i ≤ S i + S i)
    (hS : ∀ ξ, Tendsto (fun i => S i ξ) l (𝓝 0)) :
    ∀ ξ, Tendsto (fun i => T i ξ) l (𝓝 0) := by
  intro ξ
  have hq : Tendsto (fun i => 2 * (inner ℂ (S i ξ) ξ).re) l (𝓝 0) := by
    simpa using ((Complex.continuous_re.tendsto _).comp
      ((hS ξ).inner (𝕜 := ℂ) (tendsto_const_nhds (x := ξ)))).const_mul 2
  exact Metric.tendsto_nhds.mpr fun ε hε =>
    ((tendsto_order.mp hq).2 (ε ^ 2) (sq_pos_of_pos hε)).mono fun i hi => by
      simpa only [dist_zero_right] using
        (sq_lt_sq₀ (norm_nonneg (T i ξ)) hε.le).mp
          ((positiveContraction_dominated_sq (T i) (S i) (hpos i) (hbound i)
            (hdom i) ξ).trans_lt hi)

local instance (V : VonNeumannAlgebra H) :
    IsClosed (V.toStarSubalgebra : Set (H →L[ℂ] H)) := vonNeumann_norm_isClosed V
local instance (V : VonNeumannAlgebra H) : StarOrderedRing V.toStarSubalgebra :=
  vonNeumannStarOrderedRing V

theorem summable_trace_positiveContractions_strong_zero (V : VonNeumannAlgebra H)
    (τ : FaithfulTracialState V.toStarSubalgebra)
    (hnormal : ∀ (T : ℕ → V.toStarSubalgebra) (S : V.toStarSubalgebra),
      (∀ m, 0 ≤ T m) → Monotone T → IsLUB (Set.range T) S →
      Tendsto (fun m => τ.positiveMap (T m)) atTop (𝓝 (τ.positiveMap S)))
    (a : ℕ → V.toStarSubalgebra) (ha : ∀ i, 0 ≤ a i) (hbound : ∀ i, ‖a i‖ ≤ 1)
    (hs : Summable (fun i => (τ.positiveMap (a i)).re)) :
    ∀ ξ, Tendsto (fun n => (a n).val ξ) atTop (𝓝 0) := by
  exact positiveContractions_dominated_strong_zero atTop (fun n => (a n).val)
    (fun n => (positiveTailEnvelope V a ha n).val) ha hbound
    (fun n => positiveTailEnvelope_dominates V a ha n n le_rfl (hbound n))
    (positiveTailEnvelope_strong_tendsto_zero V τ hnormal a ha hs)


theorem positiveContraction_small_trace_strong (V : VonNeumannAlgebra H)
    (τ : FaithfulTracialState V.toStarSubalgebra)
    (hnormal : ∀ (T : ℕ → V.toStarSubalgebra) (S : V.toStarSubalgebra),
      (∀ m, 0 ≤ T m) → Monotone T → IsLUB (Set.range T) S →
      Tendsto (fun m => τ.positiveMap (T m)) atTop (𝓝 (τ.positiveMap S)))
    (ξ : H) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ a : V.toStarSubalgebra, 0 ≤ a → ‖a‖ ≤ 1 →
      (τ.positiveMap a).re < δ → ‖a.val ξ‖ < ε := by
  by_contra! h
  choose a ha hb ht hbad using fun n : ℕ => h ((1 / 2 : ℝ) ^ n)
    (pow_pos (by norm_num) n)
  have hs : Summable (fun n => (τ.positiveMap (a n)).re) :=
    Summable.of_nonneg_of_le
      (fun n => (Complex.nonneg_iff.mp (τ.positiveMap.map_nonneg (ha n))).1)
      (fun n => (ht n).le) (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp
    (summable_trace_positiveContractions_strong_zero V τ hnormal a ha hb hs ξ) ε hε).exists
  exact (not_lt_of_ge (hbad n)) (by simpa only [dist_zero_right] using hn)
end CStarAbsorption
