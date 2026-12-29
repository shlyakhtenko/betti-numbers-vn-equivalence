import CStarAbsorption.TraceGNSAdjointVector
import CStarAbsorption.VonNeumannStarOrder

/-! The faithful tracial vector state on the GNS bicommutant. -/
namespace CStarAbsorption
open Filter
open scoped Topology ComplexOrder
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

noncomputable def traceGNSPositiveMap (φ : FaithfulTracialState B) :
    (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra →ₚ[ℂ] ℂ where
  toFun a := inner ℂ (traceHilbertInclusion (faithfulTraceOfState φ) 1)
    (a.val (traceHilbertInclusion (faithfulTraceOfState φ) 1))
  map_add' a b := inner_add_right _ _ _
  map_smul' c a := inner_smul_right _ _ _
  monotone' := by
    intro a b hab
    have h := ((ContinuousLinearMap.le_def a.val b.val).mp hab).inner_nonneg_right
      (traceHilbertInclusion (faithfulTraceOfState φ) 1)
    simpa only [ContinuousLinearMap.sub_apply, inner_sub_right, sub_nonneg] using h

noncomputable def traceGNSState (φ : FaithfulTracialState B) :
    let N := operatorBicommutant (traceHilbertRepresentation φ).range
    letI := vonNeumann_norm_isClosed N
    letI := vonNeumannStarOrderedRing N
    FaithfulTracialState N.toStarSubalgebra := by
  let N := operatorBicommutant (traceHilbertRepresentation φ).range
  letI := vonNeumann_norm_isClosed N
  letI := vonNeumannStarOrderedRing N
  refine { positiveMap := traceGNSPositiveMap φ
           normalized := ?_
           faithful := ?_
           tracial := fun a b => traceGNS_vector_tracial φ a.val b.val a.property b.property }
  · change inner ℂ (traceHilbertInclusion (faithfulTraceOfState φ) 1)
      (traceHilbertInclusion (faithfulTraceOfState φ) 1) = 1
    simp [inner_self_eq_norm_sq_to_K, traceHilbert_unit_norm]
  · intro a ha
    change inner ℂ (traceHilbertInclusion (faithfulTraceOfState φ) 1)
      ((star a.val * a.val) (traceHilbertInclusion (faithfulTraceOfState φ) 1)) = 0 at ha
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, inner_self_eq_zero] at ha
    apply Subtype.ext
    exact traceGNS_vector_injective φ a.val 0 a.property N.toStarSubalgebra.zero_mem
      (by simpa only [ContinuousLinearMap.zero_apply] using ha)

theorem traceGNSPositiveMap_normal (φ : FaithfulTracialState B) {I : Type*}
    [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I]
    (T : I → (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra)
    (S : (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra)
    (hpos : ∀ i, 0 ≤ T i) (hmono : Monotone T) (hS : IsLUB (Set.range T) S) :
    Tendsto (fun i => traceGNSPositiveMap φ (T i)) atTop (𝓝 (traceGNSPositiveMap φ S)) :=
  tendsto_const_nhds.inner (vonNeumann_positive_tendsto_isLUB _ T S hpos hmono hS _)

end CStarAbsorption
