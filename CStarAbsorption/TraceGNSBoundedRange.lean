import CStarAbsorption.VectorStateHomIsometry

/-! Bounded image balls are closed in the vector L2 topology. -/
namespace CStarAbsorption
open Filter
open scoped Topology ComplexOrder
variable {B H : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem traceGNS_bounded_range_limit (φ : FaithfulTracialState B) (Ω : H)
    (g : (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra
      →⋆ₐ[ℂ] (H →L[ℂ] H))
    (htrace : ∀ a, inner ℂ Ω (g a Ω) =
      inner ℂ (traceHilbertInclusion (faithfulTraceOfState φ) 1)
        (a.val (traceHilbertInclusion (faithfulTraceOfState φ) 1)))
    (T : ℕ → (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ n, ‖(T n).val‖ ≤ M) (y : H)
    (hlim : Tendsto (fun n => g (T n) Ω) atTop (𝓝 y)) :
    ∃ a : (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra,
      ‖a.val‖ ≤ M ∧ g a Ω = y := by
  have hc : CauchySeq (fun n => (T n).val
      (traceHilbertInclusion (faithfulTraceOfState φ) 1)) :=
    (vectorStateHom_cauchy_iff _ _ Ω g htrace T).mp
      (cauchy_map_iff_exists_tendsto.mpr ⟨y, hlim⟩)
  obtain ⟨S, hS, hboundS, hstrong⟩ := traceGNS_bounded_cauchy_limit φ
    (fun n => (T n).val) (fun n => (T n).property) M hM hbound hc
  let a : (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra := ⟨S, hS⟩
  refine ⟨a, hboundS, ?_⟩
  exact tendsto_nhds_unique
    (vectorStateHom_tendsto atTop _ _ Ω g htrace T a
      (hstrong (traceHilbertInclusion (faithfulTraceOfState φ) 1))) hlim

theorem traceGNS_bounded_range_isClosed (φ : FaithfulTracialState B) (Ω : H)
    (g : (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra
      →⋆ₐ[ℂ] (H →L[ℂ] H))
    (htrace : ∀ a, inner ℂ Ω (g a Ω) =
      inner ℂ (traceHilbertInclusion (faithfulTraceOfState φ) 1)
        (a.val (traceHilbertInclusion (faithfulTraceOfState φ) 1)))
    (M : ℝ) (hM : 0 ≤ M) :
    IsClosed {y : H | ∃ a :
      (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra,
        ‖a.val‖ ≤ M ∧ g a Ω = y} := by
  apply isSeqClosed_iff_isClosed.mp
  intro y z hy hz
  choose T hbound hT using hy
  apply traceGNS_bounded_range_limit φ Ω g htrace T M hM hbound z
  simpa only [hT] using hz

theorem traceGNS_bounded_range_operator_limit (φ : FaithfulTracialState B)
    (V : VonNeumannAlgebra H) (Ω : H)
    (hsep : ∀ R : H →L[ℂ] H, R ∈ V → R Ω = 0 → R = 0)
    (g : (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra
      →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hg : ∀ a, g a ∈ V)
    (htrace : ∀ a, inner ℂ Ω (g a Ω) =
      inner ℂ (traceHilbertInclusion (faithfulTraceOfState φ) 1)
        (a.val (traceHilbertInclusion (faithfulTraceOfState φ) 1)))
    (T : ℕ → (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ n, ‖(T n).val‖ ≤ M)
    (z : H →L[ℂ] H) (hz : z ∈ V)
    (hlim : Tendsto (fun n => g (T n) Ω) atTop (𝓝 (z Ω))) :
    ∃ a : (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra,
      ‖a.val‖ ≤ M ∧ g a = z := by
  obtain ⟨a, ha, he⟩ := traceGNS_bounded_range_limit φ Ω g htrace T M hM hbound (z Ω) hlim
  refine ⟨a, ha, sub_eq_zero.mp (hsep (g a - z) ?_ ?_)⟩
  · exact V.toStarSubalgebra.sub_mem (hg a) hz
  · simpa only [ContinuousLinearMap.sub_apply, he, sub_self]

end CStarAbsorption
