import CStarAbsorption.VectorAAPGNSBudgets
import Mathlib.Analysis.SpecificLimits.Basic

/-! Arbitrarily near GNS isomorphisms with operator-norm-small implementation. -/
namespace CStarAbsorption
open scoped ComplexOrder
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

set_option maxHeartbeats 800000 in
theorem relativeVectorAAP_gns_nearby_isomorphism (φ : FaithfulTracialState B)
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
    (ha : ∀ n, (a n).val ∈ P)
    (hz : DenseRange (fun i => (z i).val (traceHilbertInclusion (faithfulTraceOfState φ) 1)))
    (hdense : ∀ b : P.toStarSubalgebra, ∀ ε : ℝ, 0 < ε → ∃ j,
      dist (b.val (traceHilbertInclusion (faithfulTraceOfState φ) 1))
        ((a j).val (traceHilbertInclusion (faithfulTraceOfState φ) 1)) < ε)
    (ε κ : ℝ) (hε : 0 < ε) (hκ : 0 < κ) :
    ∃ Φ : P.toStarSubalgebra ≃⋆ₐ[ℂ]
        (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra,
    ∃ U : (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra,
      (∀ b, inner ℂ (traceHilbertInclusion (faithfulTraceOfState φ) 1)
        ((Φ b).val (traceHilbertInclusion (faithfulTraceOfState φ) 1)) =
        inner ℂ (traceHilbertInclusion (faithfulTraceOfState φ) 1)
          (b.val (traceHilbertInclusion (faithfulTraceOfState φ) 1))) ∧
      (∀ b : P.toStarSubalgebra, b.val ∈ Q → (Φ b).val = b.val) ∧
      (∀ b : P.toStarSubalgebra, StarSubalgebra.inclusion hPM b ∈ F →
        ‖((Φ b).val - b.val) (traceHilbertInclusion (faithfulTraceOfState φ) 1)‖ < ε) ∧
      star U * U = 1 ∧ U * star U = 1 ∧ ‖U - 1‖ < κ ∧
      ∀ b : P.toStarSubalgebra, b.val ∈ E → (Φ b).val = U.val * b.val * star U.val := by
  obtain ⟨Φ, U, ht, hf, hm, hl, hr, hU, hi⟩ :=
    relativeVectorAAP_gns_isomorphism_of_budgets φ P hPM Q E h F hF hFP a z
      (fun n => (ε / 2) / 2 / 2 ^ n) (fun n => (κ / 2) / 2 / 2 ^ n)
      ha (fun n => by positivity) (fun n => by positivity) hz
      (summable_geometric_two' (ε / 2)) (summable_geometric_two' (κ / 2)) hdense
  refine ⟨Φ, U, ht, hf, ?_, hl, hr, ?_, hi⟩
  · intro b hb
    have he := hm b hb
    rw [tsum_geometric_two'] at he
    linarith
  · rw [tsum_geometric_two'] at hU
    linarith

end CStarAbsorption
