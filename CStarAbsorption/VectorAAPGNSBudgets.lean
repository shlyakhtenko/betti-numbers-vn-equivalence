import CStarAbsorption.VectorAAPGNSIsomorphism

/-! Direct construction of GNS isomorphisms from local vector AAP. -/
namespace CStarAbsorption
open scoped ComplexOrder
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

set_option maxHeartbeats 800000 in
theorem relativeVectorAAP_gns_isomorphism_of_budgets (φ : FaithfulTracialState B)
    (P : VonNeumannAlgebra (TraceHilbert (faithfulTraceOfState φ)))
    (hPM : P.toStarSubalgebra ≤
      (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra)
    (Q E : StarSubalgebra ℂ (TraceHilbert (faithfulTraceOfState φ) →L[ℂ]
      TraceHilbert (faithfulTraceOfState φ)))
    (h : RelativeVectorAAPWithImplementation
      (traceHilbertInclusion (faithfulTraceOfState φ) 1)
      (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra
      P.toStarSubalgebra Q E)
    (F : Set (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra)
    (hF : F.Finite) (hFP : ∀ b ∈ F, b.val ∈ P)
    (a z : ℕ → (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra)
    (d k : ℕ → ℝ)
    (ha : ∀ n, (a n).val ∈ P)
    (hdpos : ∀ n, 0 < d n) (hkpos : ∀ n, 0 < k n)
    (hz : DenseRange (fun i => (z i).val (traceHilbertInclusion (faithfulTraceOfState φ) 1)))
    (hd : Summable d) (hk : Summable k)
    (hdense : ∀ b : P.toStarSubalgebra, ∀ ε : ℝ, 0 < ε → ∃ j,
      dist (b.val (traceHilbertInclusion (faithfulTraceOfState φ) 1))
        ((a j).val (traceHilbertInclusion (faithfulTraceOfState φ) 1)) < ε) :
    ∃ Φ : P.toStarSubalgebra ≃⋆ₐ[ℂ]
        (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra,
    ∃ U : (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra,
      (∀ b, inner ℂ (traceHilbertInclusion (faithfulTraceOfState φ) 1)
        ((Φ b).val (traceHilbertInclusion (faithfulTraceOfState φ) 1)) =
        inner ℂ (traceHilbertInclusion (faithfulTraceOfState φ) 1)
          (b.val (traceHilbertInclusion (faithfulTraceOfState φ) 1))) ∧
      (∀ b : P.toStarSubalgebra, b.val ∈ Q → (Φ b).val = b.val) ∧
      (∀ b : P.toStarSubalgebra, StarSubalgebra.inclusion hPM b ∈ F →
        ‖((Φ b).val - b.val) (traceHilbertInclusion (faithfulTraceOfState φ) 1)‖ ≤ ∑' n, d n) ∧
      star U * U = 1 ∧ U * star U = 1 ∧ ‖U - 1‖ ≤ ∑' n, k n ∧
      ∀ b : P.toStarSubalgebra, b.val ∈ E → (Φ b).val = U.val * b.val * star U.val := by
  obtain ⟨s, hs0, hs⟩ := vectorApproximationSequence_exists
    (operatorBicommutant (traceHilbertRepresentation φ).range)
    (traceHilbertInclusion (faithfulTraceOfState φ) 1) P.toStarSubalgebra Q E h
    F hF hFP a (fun n => z (Nat.unpair n).1) ha d k hdpos hkpos
  obtain ⟨Φ, U, _, ht, hfix, hUl, hUr, hUb, hi, hm⟩ :=
    vectorApproximationSequence_gns_equiv φ P hPM Q E s a z d k hs hz hd hk hdense
  refine ⟨Φ, U, ht, hfix, ?_, hUl, hUr, ?_, hi⟩
  · intro b hb
    have he := hm b (by simpa only [hs0, initialVectorApproximationStage] using hb)
    simpa only [hs0, initialVectorApproximationStage, dist_eq_norm,
      ContinuousLinearMap.sub_apply] using he
  · simpa only [hs0, initialVectorApproximationStage] using hUb

end CStarAbsorption
