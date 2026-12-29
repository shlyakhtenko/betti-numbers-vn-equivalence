import CStarAbsorption.VectorAAPDenseConvergence
import CStarAbsorption.TraceGNSEmbeddingLimit

/-! Actual homomorphism limits for the recursively constructed vector-AAP sequence. -/
namespace CStarAbsorption
open Filter
open scoped Topology ComplexOrder
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

theorem vectorApproximationSequence_gns_hom_limit (φ : FaithfulTracialState B)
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
    (hs : ∀ n, VectorApproximationTransition (s n) (s (n + 1)) (a n) (z n) (d n) (k n))
    (hd : Summable d)
    (hdense : ∀ b : P.toStarSubalgebra, ∀ ε : ℝ, 0 < ε → ∃ j,
      dist (b.val (traceHilbertInclusion (faithfulTraceOfState φ) 1))
        ((a j).val (traceHilbertInclusion (faithfulTraceOfState φ) 1)) < ε) :
    ∃ g : P.toStarSubalgebra →⋆ₐ[ℂ]
        (TraceHilbert (faithfulTraceOfState φ) →L[ℂ] TraceHilbert (faithfulTraceOfState φ)),
      (∀ b, g b ∈ operatorBicommutant (traceHilbertRepresentation φ).range) ∧
      (∀ b x, Tendsto (fun n => ((s n).map (StarSubalgebra.inclusion hPM b)).val x)
        atTop (𝓝 (g b x))) ∧
      (∀ b, inner ℂ (traceHilbertInclusion (faithfulTraceOfState φ) 1)
        (g b (traceHilbertInclusion (faithfulTraceOfState φ) 1)) =
        inner ℂ (traceHilbertInclusion (faithfulTraceOfState φ) 1)
          (b.val (traceHilbertInclusion (faithfulTraceOfState φ) 1))) ∧
      Function.Injective g ∧
      ∀ b : P.toStarSubalgebra, b.val ∈ Q → g b = b.val := by
  let M := operatorBicommutant (traceHilbertRepresentation φ).range
  letI := vonNeumann_norm_isClosed P
  let f (n : ℕ) : P.toStarSubalgebra →⋆ₐ[ℂ]
      (TraceHilbert (faithfulTraceOfState φ) →L[ℂ] TraceHilbert (faithfulTraceOfState φ)) :=
    M.toStarSubalgebra.subtype.comp
      (((s n).map : M.toStarSubalgebra →⋆ₐ[ℂ] M.toStarSubalgebra).comp
        (StarSubalgebra.inclusion hPM))
  have hc (b : P.toStarSubalgebra) : CauchySeq (fun n => f n b
      (traceHilbertInclusion (faithfulTraceOfState φ) 1)) := by
    obtain ⟨y, hy⟩ := vectorApproximationSequence_source_limit s a z d k hs hd
      (fun c hc ε hε => hdense ⟨c.val, hc⟩ ε hε)
      (StarSubalgebra.inclusion hPM b) b.property
    exact hy.cauchySeq
  obtain ⟨g, hg, hlim⟩ := traceGNS_cauchy_hom_limit φ f
    (fun n b => ((s n).map (StarSubalgebra.inclusion hPM b)).property) hc
  have ht (b : P.toStarSubalgebra) :
      inner ℂ (traceHilbertInclusion (faithfulTraceOfState φ) 1)
        (g b (traceHilbertInclusion (faithfulTraceOfState φ) 1)) =
      inner ℂ (traceHilbertInclusion (faithfulTraceOfState φ) 1)
        (b.val (traceHilbertInclusion (faithfulTraceOfState φ) 1)) :=
    strongLimit_vector_state atTop f (fun b => g b) hlim
      (traceHilbertInclusion (faithfulTraceOfState φ) 1)
      (fun c => inner ℂ (traceHilbertInclusion (faithfulTraceOfState φ) 1)
        (c.val (traceHilbertInclusion (faithfulTraceOfState φ) 1)))
      (fun n c => (s n).trace (StarSubalgebra.inclusion hPM c)) b
  refine ⟨g, hg, hlim, ht, ?_, ?_⟩
  · intro b c hbc
    have he := vectorStateHom_dist P.toStarSubalgebra
      (traceHilbertInclusion (faithfulTraceOfState φ) 1)
      (traceHilbertInclusion (faithfulTraceOfState φ) 1) g ht b c
    rw [hbc, dist_self] at he
    apply Subtype.ext
    exact traceGNS_vector_injective φ b.val c.val (hPM b.property) (hPM c.property)
      (dist_eq_zero.mp he.symm)
  · intro b hb
    exact strongLimit_fixed atTop f (fun b => g b) hlim b b.val
      (fun n => congrArg Subtype.val ((s n).fixed (StarSubalgebra.inclusion hPM b) hb))

end CStarAbsorption
