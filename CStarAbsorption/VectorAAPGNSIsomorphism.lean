import CStarAbsorption.VectorAAPGNSLimit
import CStarAbsorption.VectorAAPRangeWitness
import CStarAbsorption.VectorAAPImplementationLimit
import CStarAbsorption.TraceGNSSubalgebraOnto

/-! Isomorphisms obtained from the recursive vector-AAP construction. -/
namespace CStarAbsorption
open Filter
open scoped Topology ComplexOrder
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

set_option maxHeartbeats 800000 in
theorem vectorApproximationSequence_gns_equiv (φ : FaithfulTracialState B)
    (P : VonNeumannAlgebra (TraceHilbert (faithfulTraceOfState φ)))
    (hPM : P.toStarSubalgebra ≤
      (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra)
    (Q E : StarSubalgebra ℂ (TraceHilbert (faithfulTraceOfState φ) →L[ℂ]
      TraceHilbert (faithfulTraceOfState φ)))
    (s : ℕ → VectorApproximationStage
      (operatorBicommutant (traceHilbertRepresentation φ).range)
      (traceHilbertInclusion (faithfulTraceOfState φ) 1) P.toStarSubalgebra Q E)
    (a z : ℕ → (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra)
    (d k : ℕ → ℝ)
    (hs : ∀ n, VectorApproximationTransition (s n) (s (n + 1)) (a n) (z (Nat.unpair n).1) (d n) (k n))
    (hz : DenseRange (fun i => (z i).val (traceHilbertInclusion (faithfulTraceOfState φ) 1)))
    (hd : Summable d) (hk : Summable k)
    (hdense : ∀ b : P.toStarSubalgebra, ∀ ε : ℝ, 0 < ε → ∃ j,
      dist (b.val (traceHilbertInclusion (faithfulTraceOfState φ) 1))
        ((a j).val (traceHilbertInclusion (faithfulTraceOfState φ) 1)) < ε) :
    ∃ Φ : P.toStarSubalgebra ≃⋆ₐ[ℂ]
        (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra,
    ∃ U : (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra,
      (∀ b x, Tendsto (fun n => ((s n).map (StarSubalgebra.inclusion hPM b)).val x)
        atTop (𝓝 ((Φ b).val x))) ∧
      (∀ b, inner ℂ (traceHilbertInclusion (faithfulTraceOfState φ) 1)
        ((Φ b).val (traceHilbertInclusion (faithfulTraceOfState φ) 1)) =
        inner ℂ (traceHilbertInclusion (faithfulTraceOfState φ) 1)
          (b.val (traceHilbertInclusion (faithfulTraceOfState φ) 1))) ∧
      (∀ b : P.toStarSubalgebra, b.val ∈ Q → (Φ b).val = b.val) ∧
      star U * U = 1 ∧ U * star U = 1 ∧ ‖U - (s 0).unitary‖ ≤ ∑' n, k n ∧
      (∀ b : P.toStarSubalgebra, b.val ∈ E → (Φ b).val = U.val * b.val * star U.val) ∧
      ∀ b : P.toStarSubalgebra, StarSubalgebra.inclusion hPM b ∈ (s 0).control →
        dist ((Φ b).val (traceHilbertInclusion (faithfulTraceOfState φ) 1))
          (((s 0).map (StarSubalgebra.inclusion hPM b)).val
            (traceHilbertInclusion (faithfulTraceOfState φ) 1)) ≤ ∑' n, d n := by
  let M := operatorBicommutant (traceHilbertRepresentation φ).range
  let Ω := traceHilbertInclusion (faithfulTraceOfState φ) 1
  obtain ⟨g, hg, hlim, ht, hinj, hfix⟩ := vectorApproximationSequence_gns_hom_limit
    φ P hPM Q E s a (fun n => z (Nat.unpair n).1) d k hs hd hdense
  let f : {b : M.toStarSubalgebra // b.val ∈ P.toStarSubalgebra} →
      TraceHilbert (faithfulTraceOfState φ) := fun b => g ⟨b.val.val, b.property⟩ Ω
  have hfdense : DenseRange f := vectorApproximationSequence_denseRange s a z hz d k hd hs f
    (fun b => hlim ⟨b.val.val, b.property⟩ Ω)
  have hgdense : DenseRange (fun b => g b Ω) := by
    have hr : Set.range f ⊆ Set.range (fun b => g b Ω) := by
      rintro _ ⟨b, rfl⟩
      exact ⟨⟨b.val.val, b.property⟩, rfl⟩
    intro y
    exact closure_mono hr (hfdense y)
  have honto := traceGNSSubalgebra_onto_of_dense_vectors φ P hPM g hg ht hgdense
  let g' : P.toStarSubalgebra →⋆ₐ[ℂ] M.toStarSubalgebra := g.codRestrict _ hg
  have hbij : Function.Bijective g' := by
    constructor
    · intro b c he
      exact hinj (congrArg Subtype.val he)
    · intro T
      obtain ⟨b, hb⟩ := honto T.val T.property
      exact ⟨b, Subtype.ext hb⟩
  obtain ⟨U, hUl, hUr, hUb, hUi⟩ := vectorApproximationSequence_limit_implementation
    s a (fun n => z (Nat.unpair n).1) d k hs hk
    (fun b => g ⟨b.val.val, b.property⟩)
    (fun b x => hlim ⟨b.val.val, b.property⟩ x)
  refine ⟨StarAlgEquiv.ofBijective g' hbij, U, hlim, ht, hfix, hUl, hUr, hUb, ?_, ?_⟩
  · intro b hb
    exact hUi ⟨StarSubalgebra.inclusion hPM b, b.property⟩ hb
  · intro b hb
    simpa only [Nat.zero_add] using vectorApproximationSequence_control_tail s a
      (fun n => z (Nat.unpair n).1) d k hd hs (StarSubalgebra.inclusion hPM b)
      (g b Ω) (hlim b Ω) 0 hb

end CStarAbsorption
