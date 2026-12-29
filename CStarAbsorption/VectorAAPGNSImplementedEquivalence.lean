import CStarAbsorption.VectorAAPGNSCharacterizations

/-! The small-unitary approximation equivalence in the faithful GNS model. -/
namespace CStarAbsorption
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

set_option maxHeartbeats 800000 in
theorem traceGNS_AAPWithImplementation_iff_nearbyIsomorphisms (φ : FaithfulTracialState B)
    (P : VonNeumannAlgebra (TraceHilbert (faithfulTraceOfState φ)))
    (hPM : P.toStarSubalgebra ≤
      (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra)
    (Q E : StarSubalgebra ℂ (TraceHilbert (faithfulTraceOfState φ) →L[ℂ]
      TraceHilbert (faithfulTraceOfState φ)))
    (hQP : Q ≤ P.toStarSubalgebra) (hEP : E ≤ P.toStarSubalgebra)
    (a z : ℕ → (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra)
    (ha : ∀ n, (a n).val ∈ P)
    (hz : DenseRange (fun i => (z i).val (traceHilbertInclusion (faithfulTraceOfState φ) 1)))
    (hdense : ∀ b : P.toStarSubalgebra, ∀ ε : ℝ, 0 < ε → ∃ j,
      dist (b.val (traceHilbertInclusion (faithfulTraceOfState φ) 1))
        ((a j).val (traceHilbertInclusion (faithfulTraceOfState φ) 1)) < ε)
    :
    let M := (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra
    let Ω := traceHilbertInclusion (faithfulTraceOfState φ) 1
    RelativeVectorAAPWithImplementation Ω M P.toStarSubalgebra Q E ↔
      RelativeVectorIsomorphismApproxWithImplementation Ω M P.toStarSubalgebra Q E hPM :=
  ⟨fun h F hF hFP ε κ hε hκ => by
    obtain ⟨Φ, U, ht, hf, hm, hl, hr, hU, hi⟩ :=
      relativeVectorAAP_gns_nearby_isomorphism φ P hPM Q E h F hF hFP a z ha hz hdense
        ε κ hε hκ
    exact ⟨Φ, U, ht, fun b hb => Subtype.ext (hf b hb), hm, hl, hr, hU,
      fun b hb => Subtype.ext (hi b hb)⟩,
    relativeVectorAAPWithImplementation_of_nearbyIsomorphisms
      (operatorBicommutant (traceHilbertRepresentation φ).range) _
      (traceGNS_cyclicEvaluation_dense φ) P.toStarSubalgebra Q E hPM hQP hEP⟩

end CStarAbsorption
