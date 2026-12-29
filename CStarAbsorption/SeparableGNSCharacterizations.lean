import CStarAbsorption.SeparableVectorSequences

/-! GNS approximation characterizations without supplied dense sequences. -/
namespace CStarAbsorption
open Filter
open scoped Topology
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

set_option maxHeartbeats 800000 in
theorem traceGNS_separable_AAP_iff_nearbyIsomorphisms (φ : FaithfulTracialState B)
    [TopologicalSpace.SeparableSpace (TraceHilbert (faithfulTraceOfState φ))]
    (P : VonNeumannAlgebra (TraceHilbert (faithfulTraceOfState φ)))
    (hPM : P.toStarSubalgebra ≤
      (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra)
    (Q : StarSubalgebra ℂ (TraceHilbert (faithfulTraceOfState φ) →L[ℂ]
      TraceHilbert (faithfulTraceOfState φ)))
    (hQP : Q ≤ P.toStarSubalgebra)
    :
    let M := (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra
    let Ω := traceHilbertInclusion (faithfulTraceOfState φ) 1
    RelativeVectorAAP Ω M P.toStarSubalgebra Q ↔
      RelativeVectorIsomorphismApprox Ω M P.toStarSubalgebra Q hPM := by
  obtain ⟨a, z, ha, hz, hdense⟩ := traceGNS_dense_sequences φ P.toStarSubalgebra hPM
  exact traceGNS_AAP_iff_nearbyIsomorphisms φ P hPM Q hQP a z ha hz hdense

set_option maxHeartbeats 800000 in
theorem traceGNS_separable_AAP_iff_normalEndomorphismLimit (φ : FaithfulTracialState B)
    [TopologicalSpace.SeparableSpace (TraceHilbert (faithfulTraceOfState φ))]
    (P : VonNeumannAlgebra (TraceHilbert (faithfulTraceOfState φ)))
    (hPM : P.toStarSubalgebra ≤
      (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra)
    (Q : StarSubalgebra ℂ (TraceHilbert (faithfulTraceOfState φ) →L[ℂ]
      TraceHilbert (faithfulTraceOfState φ)))
    (hQP : Q ≤ P.toStarSubalgebra)
    :
    let M := (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra
    let Ω := traceHilbertInclusion (faithfulTraceOfState φ) 1
    RelativeVectorAAP Ω M P.toStarSubalgebra Q ↔
    ∃ ρ : M →⋆ₐ[ℂ] M, ∃ α : ℕ → M ≃⋆ₐ[ℂ] M,
      Set.range ρ = {x : M | x.val ∈ P} ∧
      (∀ x, inner ℂ Ω ((ρ x).val Ω) = inner ℂ Ω (x.val Ω)) ∧
      (∀ n x, inner ℂ Ω ((α n x).val Ω) = inner ℂ Ω (x.val Ω)) ∧
      (∀ n (x : M), x.val ∈ Q → α n x = x) ∧
      (∀ x, Tendsto (fun n => (α n x).val Ω) atTop (𝓝 ((ρ x).val Ω))) ∧
      ∀ (I : Type*) [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I]
        (T : I → M) (S : M), (∀ i, 0 ≤ T i) → Monotone T → IsLUB (Set.range T) S →
          IsLUB (Set.range (fun i => (ρ (T i)).val)) (ρ S).val := by
  obtain ⟨a, z, ha, hz, hdense⟩ := traceGNS_dense_sequences φ P.toStarSubalgebra hPM
  exact traceGNS_AAP_iff_normalEndomorphismLimit φ P hPM Q hQP a z ha hz hdense

set_option maxHeartbeats 800000 in
theorem traceGNS_separable_AAPWithImplementation_iff_nearbyIsomorphisms (φ : FaithfulTracialState B)
    [TopologicalSpace.SeparableSpace (TraceHilbert (faithfulTraceOfState φ))]
    (P : VonNeumannAlgebra (TraceHilbert (faithfulTraceOfState φ)))
    (hPM : P.toStarSubalgebra ≤
      (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra)
    (Q E : StarSubalgebra ℂ (TraceHilbert (faithfulTraceOfState φ) →L[ℂ]
      TraceHilbert (faithfulTraceOfState φ)))
    (hQP : Q ≤ P.toStarSubalgebra) (hEP : E ≤ P.toStarSubalgebra)
    :
    let M := (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra
    let Ω := traceHilbertInclusion (faithfulTraceOfState φ) 1
    RelativeVectorAAPWithImplementation Ω M P.toStarSubalgebra Q E ↔
      RelativeVectorIsomorphismApproxWithImplementation Ω M P.toStarSubalgebra Q E hPM := by
  obtain ⟨a, z, ha, hz, hdense⟩ := traceGNS_dense_sequences φ P.toStarSubalgebra hPM
  exact traceGNS_AAPWithImplementation_iff_nearbyIsomorphisms φ P hPM Q E hQP hEP
    a z ha hz hdense

end CStarAbsorption
