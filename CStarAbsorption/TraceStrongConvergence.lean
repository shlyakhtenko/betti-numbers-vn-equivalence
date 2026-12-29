import CStarAbsorption.TraceRightMultiplication
import CStarAbsorption.BoundedDenseConvergence

/-! Strong convergence of bounded trace-GNS operators from their vacuum values. -/
namespace CStarAbsorption
open Filter
open scoped Topology ComplexOrder CStarAlgebra
variable {C : Type*} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]

theorem trace_bounded_vacuum_zero_strong (ψ : FaithfulTracialState C) {I : Type*}
    (x : I → C) (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ n, ‖x n‖ ≤ M) (l : Filter I)
    (hv : Tendsto (fun n => traceHilbertRepresentation ψ (x n)
      (traceHilbertInclusion (faithfulTraceOfState ψ) 1)) l (𝓝 0))
    (ξ : TraceHilbert (faithfulTraceOfState ψ)) :
    Tendsto (fun n => traceHilbertRepresentation ψ (x n) ξ) l (𝓝 0) := by
  apply boundedOperators_tendsto_zero_of_denseRange
    (fun a : C => traceHilbertRight ψ a (traceHilbertInclusion (faithfulTraceOfState ψ) 1))
    (traceHilbertRight_cyclic ψ) (fun n => traceHilbertRepresentation ψ (x n))
    M hM (fun n => (NonUnitalStarAlgHom.norm_apply_le (traceHilbertRepresentation ψ) (x n)).trans (hbound n))
    l ?_ ξ
  exact fun a =>
    (congrArg (fun f => Tendsto f l (𝓝 0))
      (funext (fun n => congrArg
        (fun T : TraceHilbert (faithfulTraceOfState ψ) →L[ℂ]
          TraceHilbert (faithfulTraceOfState ψ) =>
            T (traceHilbertInclusion (faithfulTraceOfState ψ) 1))
        (traceHilbertLeft_right_commute ψ (x n) a)))).mpr
      ((map_zero (traceHilbertRight ψ a)) ▸
        (traceHilbertRight ψ a).continuous.continuousAt.tendsto.comp hv)

end CStarAbsorption
