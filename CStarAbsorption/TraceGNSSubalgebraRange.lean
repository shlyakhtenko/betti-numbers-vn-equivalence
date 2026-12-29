import CStarAbsorption.VectorStateHomIsometry
import CStarAbsorption.TraceGNSSubalgebraCompleteness

/-! Bounded image balls are closed in the vector L2 topology. -/
namespace CStarAbsorption
open Filter
open scoped Topology ComplexOrder
variable {B H : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem traceGNS_subalgebra_bounded_range_limit (φ : FaithfulTracialState B)
    (P : VonNeumannAlgebra (TraceHilbert (faithfulTraceOfState φ)))
    (hP : P.toStarSubalgebra ≤
      (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra) (Ω : H)
    (g : P.toStarSubalgebra
      →⋆ₐ[ℂ] (H →L[ℂ] H))
    (htrace : ∀ a, inner ℂ Ω (g a Ω) =
      inner ℂ (traceHilbertInclusion (faithfulTraceOfState φ) 1)
        (a.val (traceHilbertInclusion (faithfulTraceOfState φ) 1)))
    (T : ℕ → P.toStarSubalgebra)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ n, ‖(T n).val‖ ≤ M) (y : H)
    (hlim : Tendsto (fun n => g (T n) Ω) atTop (𝓝 y)) :
    ∃ a : P.toStarSubalgebra,
      ‖a.val‖ ≤ M ∧ g a Ω = y := by
  have hc : CauchySeq (fun n => (T n).val
      (traceHilbertInclusion (faithfulTraceOfState φ) 1)) :=
    (vectorStateHom_cauchy_iff _ _ Ω g htrace T).mp
      (cauchy_map_iff_exists_tendsto.mpr ⟨y, hlim⟩)
  obtain ⟨S, hS, hboundS, hstrong⟩ := traceGNS_subalgebra_bounded_cauchy_limit φ P hP
    (fun n => (T n).val) (fun n => (T n).property) M hM hbound hc
  let a : P.toStarSubalgebra := ⟨S, hS⟩
  refine ⟨a, hboundS, ?_⟩
  exact tendsto_nhds_unique
    (vectorStateHom_tendsto atTop _ _ Ω g htrace T a
      (hstrong (traceHilbertInclusion (faithfulTraceOfState φ) 1))) hlim

theorem traceGNS_subalgebra_bounded_range_isClosed (φ : FaithfulTracialState B)
    (P : VonNeumannAlgebra (TraceHilbert (faithfulTraceOfState φ)))
    (hP : P.toStarSubalgebra ≤
      (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra) (Ω : H)
    (g : P.toStarSubalgebra
      →⋆ₐ[ℂ] (H →L[ℂ] H))
    (htrace : ∀ a, inner ℂ Ω (g a Ω) =
      inner ℂ (traceHilbertInclusion (faithfulTraceOfState φ) 1)
        (a.val (traceHilbertInclusion (faithfulTraceOfState φ) 1)))
    (M : ℝ) (hM : 0 ≤ M) :
    IsClosed {y : H | ∃ a :
      P.toStarSubalgebra,
        ‖a.val‖ ≤ M ∧ g a Ω = y} := by
  apply isSeqClosed_iff_isClosed.mp
  intro y z hy hz
  choose T hbound hT using hy
  apply traceGNS_subalgebra_bounded_range_limit φ P hP Ω g htrace T M hM hbound z
  simpa only [hT] using hz

end CStarAbsorption
