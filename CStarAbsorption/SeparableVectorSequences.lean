import CStarAbsorption.VectorAAPGNSImplementedEquivalence

/-! Countable vector controls obtained from Hilbert-space separability. -/
namespace CStarAbsorption
variable {A H : Type*} [Nonempty A]
  [MetricSpace H] [TopologicalSpace.SeparableSpace H]

theorem exists_vector_dense_sequence (f : A → H) :
    ∃ a : ℕ → A, ∀ b : A, ∀ ε : ℝ, 0 < ε → ∃ n, dist (f b) (f (a n)) < ε := by
  letI : Nonempty (Set.range f) := ⟨⟨f (Classical.arbitrary A), Set.mem_range_self _⟩⟩
  obtain ⟨v, hv⟩ := TopologicalSpace.exists_dense_seq (Set.range f)
  exact ⟨fun n => Classical.choose (v n).property, fun b ε hε =>
    match Metric.denseRange_iff.mp hv ⟨f b, Set.mem_range_self b⟩ ε hε with
    | ⟨n, hn⟩ => ⟨n, (congrArg (fun y => dist (f b) y)
        (Classical.choose_spec (v n).property)).trans_lt hn⟩⟩

theorem exists_dense_vector_range_sequence (f : A → H) (hf : DenseRange f) :
    ∃ a : ℕ → A, DenseRange (fun n => f (a n)) := by
  obtain ⟨a, ha⟩ := exists_vector_dense_sequence f
  exact ⟨a, Metric.denseRange_iff.mpr (fun y ε hε =>
    match Metric.denseRange_iff.mp hf y (ε / 2) (half_pos hε) with
    | ⟨b, hb⟩ => match ha b (ε / 2) (half_pos hε) with
      | ⟨n, hn⟩ => ⟨n, ((dist_triangle y (f b) (f (a n))).trans_lt
          (add_lt_add hb hn)).trans_eq (add_halves ε)⟩)⟩

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

theorem traceGNS_dense_sequences (φ : FaithfulTracialState B)
    [TopologicalSpace.SeparableSpace (TraceHilbert (faithfulTraceOfState φ))]
    (P : StarSubalgebra ℂ (TraceHilbert (faithfulTraceOfState φ) →L[ℂ]
      TraceHilbert (faithfulTraceOfState φ)))
    (hPM : P ≤ (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra) :
    let M := (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra
    let Ω := traceHilbertInclusion (faithfulTraceOfState φ) 1
    ∃ a z : ℕ → M, (∀ n, (a n).val ∈ P) ∧ DenseRange (fun n => (z n).val Ω) ∧
      ∀ b : P, ∀ ε : ℝ, 0 < ε → ∃ n, dist (b.val Ω) ((a n).val Ω) < ε := by
  obtain ⟨b, hb⟩ := exists_vector_dense_sequence
    (fun b : P => b.val (traceHilbertInclusion (faithfulTraceOfState φ) 1))
  obtain ⟨z, hz⟩ := exists_dense_vector_range_sequence
    (cyclicEvaluation
      (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra.subtype.toAlgHom
      (traceHilbertInclusion (faithfulTraceOfState φ) 1)) (traceGNS_cyclicEvaluation_dense φ)
  exact ⟨fun n => StarSubalgebra.inclusion hPM (b n), z, fun n => (b n).property, hz, hb⟩

end CStarAbsorption
