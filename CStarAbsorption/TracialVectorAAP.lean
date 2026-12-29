import CStarAbsorption.TracialAAPTransport
import CStarAbsorption.VectorStateAutomorphismNormal
import CStarAbsorption.VectorAAPGNSCharacterizations
import CStarAbsorption.TraceGNSState

/-! Exact comparison of trace-L2 and cyclic vector-state local AAP. -/
namespace CStarAbsorption
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local instance (M : VonNeumannAlgebra H) :
    IsClosed (M.toStarSubalgebra : Set (H →L[ℂ] H)) := vonNeumann_norm_isClosed M
local instance (M : VonNeumannAlgebra H) : StarOrderedRing M.toStarSubalgebra :=
  vonNeumannStarOrderedRing M

theorem traceHilbertInclusion_norm_eq_vector (M : VonNeumannAlgebra H)
    (τ : FaithfulTracialState M.toStarSubalgebra) (Ω : H)
    (ht : ∀ a, τ.positiveMap a = inner ℂ Ω (a.val Ω)) (a : M.toStarSubalgebra) :
    ‖traceHilbertInclusion (faithfulTraceOfState τ) a‖ = ‖a.val Ω‖ := by
  have h := ht (star a * a)
  change τ.positiveMap (star a * a) = inner ℂ Ω ((star a.val * a.val) Ω) at h
  simpa only [norm_eq_sqrt_re_inner (𝕜 := ℂ), traceHilbertInclusion_inner,
    ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right] using
    congrArg (fun z : ℂ => Real.sqrt z.re) h

theorem relativeTracialAAP_iff_vector (M : VonNeumannAlgebra H)
    (τ : FaithfulTracialState M.toStarSubalgebra) (Ω : H)
    (ht : ∀ a, τ.positiveMap a = inner ℂ Ω (a.val Ω))
    (hcyc : DenseRange (cyclicEvaluation M.toStarSubalgebra.subtype.toAlgHom Ω))
    (N Q : StarSubalgebra ℂ (H →L[ℂ] H)) :
    RelativeTracialAAP τ (N.comap M.toStarSubalgebra.subtype)
      (Q.comap M.toStarSubalgebra.subtype) ↔
    RelativeVectorAAP Ω M.toStarSubalgebra N Q := by
  unfold RelativeTracialAAP RelativeVectorAAP
  simp only [traceHilbertInclusion_norm_eq_vector M τ Ω ht, ht]
  constructor
  · intro h F hF hFN z η ε hη hε
    obtain ⟨α, hs, hq, hf, hb⟩ := h F hF hFN z η ε hη hε
    exact ⟨α, vectorStateAutomorphism_wot_continuous M Ω hcyc α hs, hs, hq, hf, hb⟩
  · intro h F hF hFN z η ε hη hε
    obtain ⟨α, _, hs, hq, hf, hb⟩ := h F hF hFN z η ε hη hε
    exact ⟨α, hs, hq, hf, hb⟩

theorem relativeTracialAAPWithImplementation_iff_vector (M : VonNeumannAlgebra H)
    (τ : FaithfulTracialState M.toStarSubalgebra) (Ω : H)
    (ht : ∀ a, τ.positiveMap a = inner ℂ Ω (a.val Ω))
    (hcyc : DenseRange (cyclicEvaluation M.toStarSubalgebra.subtype.toAlgHom Ω))
    (N Q E : StarSubalgebra ℂ (H →L[ℂ] H)) :
    RelativeTracialAAPWithImplementation τ (N.comap M.toStarSubalgebra.subtype)
      (Q.comap M.toStarSubalgebra.subtype) (E.comap M.toStarSubalgebra.subtype) ↔
    RelativeVectorAAPWithImplementation Ω M.toStarSubalgebra N Q E := by
  unfold RelativeTracialAAPWithImplementation RelativeVectorAAPWithImplementation
  simp only [traceHilbertInclusion_norm_eq_vector M τ Ω ht, ht]
  constructor
  · intro h F hF hFN z η ε κ hη hε hκ
    obtain ⟨α, U, hs, hq, hf, hb⟩ := h F hF hFN z η ε κ hη hε hκ
    exact ⟨α, U, vectorStateAutomorphism_wot_continuous M Ω hcyc α hs, hs, hq, hf, hb⟩
  · intro h F hF hFN z η ε κ hη hε hκ
    obtain ⟨α, U, _, hs, hq, hf, hb⟩ := h F hF hFN z η ε κ hη hε hκ
    exact ⟨α, U, hs, hq, hf, hb⟩

theorem traceGNS_relativeTracialAAP_iff_vector
    {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (φ : FaithfulTracialState B)
    (N Q : StarSubalgebra ℂ (TraceHilbert (faithfulTraceOfState φ) →L[ℂ]
      TraceHilbert (faithfulTraceOfState φ))) :
    let M := operatorBicommutant (traceHilbertRepresentation φ).range
    RelativeTracialAAP (traceGNSState φ) (N.comap M.toStarSubalgebra.subtype)
      (Q.comap M.toStarSubalgebra.subtype) ↔
    RelativeVectorAAP (traceHilbertInclusion (faithfulTraceOfState φ) 1)
      M.toStarSubalgebra N Q :=
  relativeTracialAAP_iff_vector _ _ _ (fun _ => rfl)
    (traceGNS_cyclicEvaluation_dense φ) N Q

theorem traceGNS_relativeTracialAAPWithImplementation_iff_vector
    {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (φ : FaithfulTracialState B)
    (N Q E : StarSubalgebra ℂ (TraceHilbert (faithfulTraceOfState φ) →L[ℂ]
      TraceHilbert (faithfulTraceOfState φ))) :
    let M := operatorBicommutant (traceHilbertRepresentation φ).range
    RelativeTracialAAPWithImplementation (traceGNSState φ) (N.comap M.toStarSubalgebra.subtype)
      (Q.comap M.toStarSubalgebra.subtype) (E.comap M.toStarSubalgebra.subtype) ↔
    RelativeVectorAAPWithImplementation (traceHilbertInclusion (faithfulTraceOfState φ) 1)
      M.toStarSubalgebra N Q E :=
  relativeTracialAAPWithImplementation_iff_vector _ _ _ (fun _ => rfl)
    (traceGNS_cyclicEvaluation_dense φ) N Q E

end CStarAbsorption
