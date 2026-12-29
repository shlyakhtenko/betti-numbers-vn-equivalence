import CStarAbsorption.VectorAAPGNSNearby
import CStarAbsorption.VectorAAPConverse
import CStarAbsorption.ScalarImplementation

/-! Ordinary nearby isomorphisms in the faithful GNS model. -/
namespace CStarAbsorption
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

set_option maxHeartbeats 800000 in
theorem relativeVectorAAP_gns_nearby_ordinary (φ : FaithfulTracialState B)
    (P : VonNeumannAlgebra (TraceHilbert (faithfulTraceOfState φ)))
    (hPM : P.toStarSubalgebra ≤
      (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra)
    (Q : StarSubalgebra ℂ (TraceHilbert (faithfulTraceOfState φ) →L[ℂ]
      TraceHilbert (faithfulTraceOfState φ)))
    (h : RelativeVectorAAP
      (traceHilbertInclusion (faithfulTraceOfState φ) 1)
      (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra
      P.toStarSubalgebra Q)
    (F : Set (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra)
    (hF : F.Finite) (hFP : ∀ b ∈ F, b.val ∈ P)
    (a z : ℕ → (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra)
    (ha : ∀ n, (a n).val ∈ P)
    (hz : DenseRange (fun i => (z i).val (traceHilbertInclusion (faithfulTraceOfState φ) 1)))
    (hdense : ∀ b : P.toStarSubalgebra, ∀ ε : ℝ, 0 < ε → ∃ j,
      dist (b.val (traceHilbertInclusion (faithfulTraceOfState φ) 1))
        ((a j).val (traceHilbertInclusion (faithfulTraceOfState φ) 1)) < ε)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Φ : P.toStarSubalgebra ≃⋆ₐ[ℂ]
        (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra,
      (∀ b, inner ℂ (traceHilbertInclusion (faithfulTraceOfState φ) 1)
        ((Φ b).val (traceHilbertInclusion (faithfulTraceOfState φ) 1)) =
        inner ℂ (traceHilbertInclusion (faithfulTraceOfState φ) 1)
          (b.val (traceHilbertInclusion (faithfulTraceOfState φ) 1))) ∧
      (∀ b : P.toStarSubalgebra, b.val ∈ Q → (Φ b).val = b.val) ∧
      (∀ b : P.toStarSubalgebra, StarSubalgebra.inclusion hPM b ∈ F →
        ‖((Φ b).val - b.val) (traceHilbertInclusion (faithfulTraceOfState φ) 1)‖ < ε) := by
  obtain ⟨Φ, U, ht, hf, hm, hU⟩ := relativeVectorAAP_gns_nearby_isomorphism φ P hPM Q ⊥
      (relativeVectorAAP_scalarImplementation _ _ _ _ h) F hF hFP a z ha hz hdense
      ε 1 hε zero_lt_one
  exact ⟨Φ, ht, hf, hm⟩

end CStarAbsorption
