import CStarAbsorption.VectorAAPGNSEndomorphism
import CStarAbsorption.VectorAAPEndomorphismConverse

/-! Approximation characterizations in the actual faithful GNS representation. -/
namespace CStarAbsorption
open Filter
open scoped Topology
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

theorem traceGNS_cyclicEvaluation_dense (φ : FaithfulTracialState B) :
    DenseRange (cyclicEvaluation
      (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra.subtype.toAlgHom
      (traceHilbertInclusion (faithfulTraceOfState φ) 1)) :=
  fun y => closure_mono
    (show Set.range (fun a : B => traceHilbertRepresentation φ a
        (traceHilbertInclusion (faithfulTraceOfState φ) 1)) ⊆
        Set.range (cyclicEvaluation
          (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra.subtype.toAlgHom
          (traceHilbertInclusion (faithfulTraceOfState φ) 1)) from
      fun _ ⟨a, ha⟩ => ⟨gnsRepresentationIntoBicommutant (traceHilbertRepresentation φ) a, ha⟩)
    (traceHilbertRepresentation_cyclic φ y)

theorem traceGNS_evaluation_injective (φ : FaithfulTracialState B) :
    Function.Injective (fun a :
      (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra =>
        a.val (traceHilbertInclusion (faithfulTraceOfState φ) 1)) :=
  fun a b hab => Subtype.ext (traceGNS_vector_injective φ a.val b.val a.property b.property hab)

set_option maxHeartbeats 800000 in
theorem traceGNS_AAP_of_endomorphismLimit (φ : FaithfulTracialState B)
    (P Q : StarSubalgebra ℂ (TraceHilbert (faithfulTraceOfState φ) →L[ℂ]
      TraceHilbert (faithfulTraceOfState φ)))
    (hPM : P ≤ (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra)
    (hQP : Q ≤ P) :
    let M := (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra
    let Ω := traceHilbertInclusion (faithfulTraceOfState φ) 1
    ∀ (ρ : M →⋆ₐ[ℂ] M) (α : ℕ → M ≃⋆ₐ[ℂ] M),
      Set.range ρ = {x : M | x.val ∈ P} →
      (∀ a, inner ℂ Ω ((ρ a).val Ω) = inner ℂ Ω (a.val Ω)) →
      (∀ n a, inner ℂ Ω ((α n a).val Ω) = inner ℂ Ω (a.val Ω)) →
      (∀ n (a : M), a.val ∈ Q → α n a = a) →
      (∀ a, Tendsto (fun n => (α n a).val Ω) atTop (𝓝 ((ρ a).val Ω))) →
      RelativeVectorAAP Ω M P Q :=
  fun ρ α hr htρ ht hf hc => relativeVectorAAP_of_nearbyIsomorphisms
    (operatorBicommutant (traceHilbertRepresentation φ).range) _
    (traceGNS_cyclicEvaluation_dense φ) P Q hPM hQP
    (vectorNearbyIsomorphisms_of_endomorphismLimit _ P Q hPM _
      (traceGNS_evaluation_injective φ) ρ α hr htρ ht hf hc)

set_option maxHeartbeats 800000 in
theorem traceGNS_AAP_iff_nearbyIsomorphisms (φ : FaithfulTracialState B)
    (P : VonNeumannAlgebra (TraceHilbert (faithfulTraceOfState φ)))
    (hPM : P.toStarSubalgebra ≤
      (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra)
    (Q : StarSubalgebra ℂ (TraceHilbert (faithfulTraceOfState φ) →L[ℂ]
      TraceHilbert (faithfulTraceOfState φ)))
    (hQP : Q ≤ P.toStarSubalgebra)
    (a z : ℕ → (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra)
    (ha : ∀ n, (a n).val ∈ P)
    (hz : DenseRange (fun i => (z i).val (traceHilbertInclusion (faithfulTraceOfState φ) 1)))
    (hdense : ∀ b : P.toStarSubalgebra, ∀ ε : ℝ, 0 < ε → ∃ j,
      dist (b.val (traceHilbertInclusion (faithfulTraceOfState φ) 1))
        ((a j).val (traceHilbertInclusion (faithfulTraceOfState φ) 1)) < ε)
    :
    let M := (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra
    let Ω := traceHilbertInclusion (faithfulTraceOfState φ) 1
    RelativeVectorAAP Ω M P.toStarSubalgebra Q ↔
      RelativeVectorIsomorphismApprox Ω M P.toStarSubalgebra Q hPM :=
  ⟨fun h F hF hFP ε hε =>
    match relativeVectorAAP_gns_nearby_ordinary φ P hPM Q h F hF hFP a z ha hz hdense ε hε with
    | ⟨Φ, ht, hf, hm⟩ => ⟨Φ, ht, fun b hb => Subtype.ext (hf b hb), hm⟩,
    relativeVectorAAP_of_nearbyIsomorphisms
      (operatorBicommutant (traceHilbertRepresentation φ).range) _
      (traceGNS_cyclicEvaluation_dense φ) P.toStarSubalgebra Q hPM hQP⟩

set_option maxHeartbeats 800000 in
theorem traceGNS_AAP_iff_normalEndomorphismLimit (φ : FaithfulTracialState B)
    (P : VonNeumannAlgebra (TraceHilbert (faithfulTraceOfState φ)))
    (hPM : P.toStarSubalgebra ≤
      (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra)
    (Q : StarSubalgebra ℂ (TraceHilbert (faithfulTraceOfState φ) →L[ℂ]
      TraceHilbert (faithfulTraceOfState φ)))
    (hQP : Q ≤ P.toStarSubalgebra)
    (a z : ℕ → (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra)
    (ha : ∀ n, (a n).val ∈ P)
    (hz : DenseRange (fun i => (z i).val (traceHilbertInclusion (faithfulTraceOfState φ) 1)))
    (hdense : ∀ b : P.toStarSubalgebra, ∀ ε : ℝ, 0 < ε → ∃ j,
      dist (b.val (traceHilbertInclusion (faithfulTraceOfState φ) 1))
        ((a j).val (traceHilbertInclusion (faithfulTraceOfState φ) 1)) < ε)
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
  constructor
  · exact fun h => relativeVectorAAP_gns_limit_endomorphism φ P hPM Q h a z ha hz hdense
  · rintro ⟨ρ, α, hr, htρ, ht, hf, hc, hn⟩
    exact traceGNS_AAP_of_endomorphismLimit φ P.toStarSubalgebra Q hPM hQP
      ρ α hr htρ ht hf hc

end CStarAbsorption
