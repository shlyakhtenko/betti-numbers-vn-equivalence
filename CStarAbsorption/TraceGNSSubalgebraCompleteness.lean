import CStarAbsorption.TraceGNSBoundedCompleteness

/-! Bounded L2 completeness for von Neumann subalgebras of the tracial GNS closure. -/
namespace CStarAbsorption
open Filter
open scoped Topology ComplexOrder
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

theorem traceGNS_subalgebra_bounded_cauchy_limit (φ : FaithfulTracialState B)
    (P : VonNeumannAlgebra (TraceHilbert (faithfulTraceOfState φ)))
    (hP : P.toStarSubalgebra ≤
      (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra)
    (T : ℕ → TraceHilbert (faithfulTraceOfState φ) →L[ℂ]
      TraceHilbert (faithfulTraceOfState φ))
    (hT : ∀ n, T n ∈ P)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ n, ‖T n‖ ≤ M)
    (hc : CauchySeq (fun n => T n (traceHilbertInclusion (faithfulTraceOfState φ) 1))) :
    ∃ S : TraceHilbert (faithfulTraceOfState φ) →L[ℂ]
        TraceHilbert (faithfulTraceOfState φ),
      S ∈ P ∧ ‖S‖ ≤ M ∧
      ∀ x, Tendsto (fun n => T n x) atTop (𝓝 (S x)) := by
  apply vonNeumann_bounded_vector_cauchy_limit
    P
    (traceHilbertInclusion (faithfulTraceOfState φ) 1) (traceHilbertRight φ)
    (traceHilbertRight_cyclic φ) T hT ?_ M hM hbound hc
  intro n a
  have hn := hP (hT n)
  change T n ∈ (operatorBicommutant (traceHilbertRepresentation φ).range : Set _) at hn
  rw [operatorBicommutant_coe] at hn
  have he := hn (traceHilbertRight φ a) (traceHilbertRight_mem_centralizer φ a)
  exact (congrArg (fun R => R (traceHilbertInclusion (faithfulTraceOfState φ) 1)) he).symm

end CStarAbsorption
