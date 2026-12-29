import CStarAbsorption.TraceConjugation
import CStarAbsorption.TraceGNSBoundedCompleteness

/-! Adjoint vectors in the actual tracial GNS bicommutant. -/
namespace CStarAbsorption
open scoped ComplexOrder
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

theorem traceHilbertRight_vector_coefficient (φ : FaithfulTracialState B) (a : B)
    (x : TraceHilbert (faithfulTraceOfState φ)) :
    inner ℂ (traceHilbertInclusion (faithfulTraceOfState φ) 1) (traceHilbertRight φ a x) =
      inner ℂ (traceHilbertInclusion (faithfulTraceOfState φ) (star a)) x := by
  refine (traceHilbertInclusion_dense (faithfulTraceOfState φ)).induction_on x
    (isClosed_eq (continuous_const.inner (traceHilbertRight φ a).continuous)
      (continuous_const.inner continuous_id)) ?_
  intro b
  simp only [traceHilbertRight_inclusion, traceHilbertInclusion_inner, star_one, one_mul,
    star_star]
  exact φ.tracial b a

theorem traceGNS_adjoint_vector (φ : FaithfulTracialState B)
    (T : TraceHilbert (faithfulTraceOfState φ) →L[ℂ] TraceHilbert (faithfulTraceOfState φ))
    (hT : T ∈ operatorBicommutant (traceHilbertRepresentation φ).range) :
    star T (traceHilbertInclusion (faithfulTraceOfState φ) 1) =
      traceConjugation φ (T (traceHilbertInclusion (faithfulTraceOfState φ) 1)) := by
  apply (traceHilbertInclusion_dense (faithfulTraceOfState φ)).eq_of_inner_left ℂ
  intro a
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
    traceConjugation_inner_symm, traceConjugation_inclusion]
  have ht := hT
  change T ∈ (operatorBicommutant (traceHilbertRepresentation φ).range : Set _) at ht
  rw [operatorBicommutant_coe] at ht
  have hc := ht (traceHilbertRight φ a) (traceHilbertRight_mem_centralizer φ a)
  have he := congrArg (fun R => R (traceHilbertInclusion (faithfulTraceOfState φ) 1)) hc
  simp only [ContinuousLinearMap.mul_apply, traceHilbertRight_inclusion, one_mul] at he
  rw [← he]
  exact traceHilbertRight_vector_coefficient φ a _

theorem traceGNS_vector_tracial (φ : FaithfulTracialState B)
    (S T : TraceHilbert (faithfulTraceOfState φ) →L[ℂ] TraceHilbert (faithfulTraceOfState φ))
    (hS : S ∈ operatorBicommutant (traceHilbertRepresentation φ).range)
    (hT : T ∈ operatorBicommutant (traceHilbertRepresentation φ).range) :
    inner ℂ (traceHilbertInclusion (faithfulTraceOfState φ) 1)
      ((S * T) (traceHilbertInclusion (faithfulTraceOfState φ) 1)) =
    inner ℂ (traceHilbertInclusion (faithfulTraceOfState φ) 1)
      ((T * S) (traceHilbertInclusion (faithfulTraceOfState φ) 1)) := by
  let Ω := traceHilbertInclusion (faithfulTraceOfState φ) 1
  calc
    inner ℂ Ω ((S * T) Ω) = inner ℂ (star S Ω) (T Ω) :=
      (ContinuousLinearMap.adjoint_inner_left S (T Ω) Ω).symm
    _ = inner ℂ (star T Ω) (S Ω) := by
      rw [traceGNS_adjoint_vector φ S hS, traceGNS_adjoint_vector φ T hT]
      exact traceConjugation_inner_symm φ _ _
    _ = inner ℂ Ω ((T * S) Ω) := ContinuousLinearMap.adjoint_inner_left T (S Ω) Ω

end CStarAbsorption
