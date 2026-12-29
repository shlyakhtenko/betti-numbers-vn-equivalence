import CStarAbsorption.VectorAAPGNSOrdinary
import CStarAbsorption.VectorAAPInverseLimit

/-! The range-exact limiting endomorphism constructed from vector AAP. -/
namespace CStarAbsorption
open Filter
open scoped Topology
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

set_option maxHeartbeats 800000 in
theorem relativeVectorAAP_gns_limit_endomorphism (φ : FaithfulTracialState B)
    (P : VonNeumannAlgebra (TraceHilbert (faithfulTraceOfState φ)))
    (hPM : P.toStarSubalgebra ≤
      (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra)
    (Q : StarSubalgebra ℂ (TraceHilbert (faithfulTraceOfState φ) →L[ℂ]
      TraceHilbert (faithfulTraceOfState φ)))
    (h : RelativeVectorAAP
      (traceHilbertInclusion (faithfulTraceOfState φ) 1)
      (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra
      P.toStarSubalgebra Q)
    (a z : ℕ → (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra)
    (ha : ∀ n, (a n).val ∈ P)
    (hz : DenseRange (fun i => (z i).val (traceHilbertInclusion (faithfulTraceOfState φ) 1)))
    (hdense : ∀ b : P.toStarSubalgebra, ∀ ε : ℝ, 0 < ε → ∃ j,
      dist (b.val (traceHilbertInclusion (faithfulTraceOfState φ) 1))
        ((a j).val (traceHilbertInclusion (faithfulTraceOfState φ) 1)) < ε)
    :
    let M := (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra
    let Ω := traceHilbertInclusion (faithfulTraceOfState φ) 1
    ∃ ρ : M →⋆ₐ[ℂ] M, ∃ α : ℕ → M ≃⋆ₐ[ℂ] M,
      Set.range ρ = {x : M | x.val ∈ P} ∧
      (∀ x, inner ℂ Ω ((ρ x).val Ω) = inner ℂ Ω (x.val Ω)) ∧
      (∀ n x, inner ℂ Ω ((α n x).val Ω) = inner ℂ Ω (x.val Ω)) ∧
      (∀ n (x : M), x.val ∈ Q → α n x = x) ∧
      (∀ x, Tendsto (fun n => (α n x).val Ω) atTop (𝓝 ((ρ x).val Ω))) ∧
      ∀ (I : Type*) [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I]
        (T : I → M) (S : M), (∀ i, 0 ≤ T i) → Monotone T → IsLUB (Set.range T) S →
          IsLUB (Set.range (fun i => (ρ (T i)).val)) (ρ S).val := by
  obtain ⟨s, hs0, hs⟩ := vectorApproximationSequence_exists
    (operatorBicommutant (traceHilbertRepresentation φ).range)
    (traceHilbertInclusion (faithfulTraceOfState φ) 1) P.toStarSubalgebra Q ⊥
    (relativeVectorAAP_scalarImplementation _ _ _ _ h)
    ∅ Set.finite_empty (fun _ hx => False.elim hx) a (fun n => z (Nat.unpair n).1) ha
    (fun n => (1 : ℝ) / 2 / 2 ^ n) (fun n => (1 : ℝ) / 2 / 2 ^ n)
    (fun n => by positivity) (fun n => by positivity)
  obtain ⟨Φ, U, hc, ht, hf, hrest⟩ :=
    vectorApproximationSequence_gns_equiv φ P hPM Q ⊥ s a z
      (fun n => (1 : ℝ) / 2 / 2 ^ n) (fun n => (1 : ℝ) / 2 / 2 ^ n)
      hs hz (summable_geometric_two' 1) (summable_geometric_two' 1) hdense
  refine ⟨vectorInverseEndomorphism _ _ hPM Φ, fun n => (s n).map.symm,
    vectorInverseEndomorphism_range _ _ hPM Φ,
    vectorInverseEndomorphism_trace _ _ hPM _ Φ ht,
    fun n => vectorStateEquiv_symm_trace _ _ (s n).map (s n).trace,
    fun n x hx => (congrArg (s n).map.symm ((s n).fixed x hx).symm).trans
      ((s n).map.symm_apply_apply x),
    fun x => vectorStateEquiv_inverse_tendsto _ _ hPM _ Φ (fun n => (s n).map)
      (fun n => (s n).trace) (fun b => hc b _) x, ?_⟩
  exact fun I _ _ _ T S hp hm hS => traceGNSHom_preserves_positive_isLUB φ
    (operatorBicommutant (traceHilbertRepresentation φ).range)
    (traceHilbertInclusion (faithfulTraceOfState φ) 1)
    ((operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra.subtype.comp
      (vectorInverseEndomorphism _ _ hPM Φ))
    (fun x => (vectorInverseEndomorphism _ _ hPM Φ x).property)
    (vectorInverseEndomorphism_trace _ _ hPM _ Φ ht) T S hp hm hS

end CStarAbsorption
