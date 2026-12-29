import CStarAbsorption.TracialIsomorphismApprox
import CStarAbsorption.TracialVectorAAP
import CStarAbsorption.CAAPComposition

/-! Exact trace-L2/vector comparison for nearby-isomorphism clauses. -/
namespace CStarAbsorption
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local instance (M : VonNeumannAlgebra H) :
    IsClosed (M.toStarSubalgebra : Set (H →L[ℂ] H)) := vonNeumann_norm_isClosed M
local instance (M : VonNeumannAlgebra H) : StarOrderedRing M.toStarSubalgebra :=
  vonNeumannStarOrderedRing M

theorem relativeTracialIsomorphismApproxWithImplementation_iff_vector
    (M : VonNeumannAlgebra H) (τ : FaithfulTracialState M.toStarSubalgebra) (Ω : H)
    (hstate : ∀ a, τ.positiveMap a = inner ℂ Ω (a.val Ω))
    (N Q E : StarSubalgebra ℂ (H →L[ℂ] H)) (hNM : N ≤ M.toStarSubalgebra) :
    RelativeTracialIsomorphismApproxWithImplementation τ
      (N.comap M.toStarSubalgebra.subtype) (Q.comap M.toStarSubalgebra.subtype)
      (E.comap M.toStarSubalgebra.subtype) ↔
    RelativeVectorIsomorphismApproxWithImplementation Ω M.toStarSubalgebra N Q E hNM := by
  let r := nestedStarSubalgebraEquiv N M.toStarSubalgebra hNM
  unfold RelativeTracialIsomorphismApproxWithImplementation
    RelativeVectorIsomorphismApproxWithImplementation
  simp only [traceHilbertInclusion_norm_eq_vector M τ Ω hstate, hstate]
  constructor
  · intro h F hF hFN ε κ hε hκ
    obtain ⟨φ, U, hs, hq, hf, hu, hu', hk, hi⟩ := h F hF hFN ε κ hε hκ
    exact ⟨r.trans φ, U, fun a => hs (r a), fun a ha => hq (r a) ha,
      fun a ha => hf (r a) ha, hu, hu', hk, fun a ha => hi (r a) ha⟩
  · intro h F hF hFN ε κ hε hκ
    obtain ⟨φ, U, hs, hq, hf, hu, hu', hk, hi⟩ := h F hF hFN ε κ hε hκ
    exact ⟨r.symm.trans φ, U, fun a => hs (r.symm a), fun a ha => hq (r.symm a) ha,
      fun a ha => hf (r.symm a) ha, hu, hu', hk, fun a ha => hi (r.symm a) ha⟩
theorem relativeTracialIsomorphismApprox_iff_vector
    (M : VonNeumannAlgebra H) (τ : FaithfulTracialState M.toStarSubalgebra) (Ω : H)
    (hstate : ∀ a, τ.positiveMap a = inner ℂ Ω (a.val Ω))
    (N Q : StarSubalgebra ℂ (H →L[ℂ] H)) (hNM : N ≤ M.toStarSubalgebra) :
    RelativeTracialIsomorphismApprox τ
      (N.comap M.toStarSubalgebra.subtype) (Q.comap M.toStarSubalgebra.subtype) ↔
    RelativeVectorIsomorphismApprox Ω M.toStarSubalgebra N Q hNM := by
  let r := nestedStarSubalgebraEquiv N M.toStarSubalgebra hNM
  unfold RelativeTracialIsomorphismApprox
    RelativeVectorIsomorphismApprox
  simp only [traceHilbertInclusion_norm_eq_vector M τ Ω hstate, hstate]
  constructor
  · intro h F hF hFN ε hε
    obtain ⟨φ, hs, hq, hf⟩ := h F hF hFN ε hε
    exact ⟨r.trans φ, fun a => hs (r a), fun a ha => hq (r a) ha,
      fun a ha => hf (r a) ha⟩
  · intro h F hF hFN ε hε
    obtain ⟨φ, hs, hq, hf⟩ := h F hF hFN ε hε
    exact ⟨r.symm.trans φ, fun a => hs (r.symm a), fun a ha => hq (r.symm a) ha,
      fun a ha => hf (r.symm a) ha⟩

theorem traceGNS_relativeTracialIsomorphismApprox_iff_vector
    {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (φ : FaithfulTracialState B)
    (N Q : StarSubalgebra ℂ (TraceHilbert (faithfulTraceOfState φ) →L[ℂ]
      TraceHilbert (faithfulTraceOfState φ)))
    (hNM : N ≤ (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra) :
    let M := operatorBicommutant (traceHilbertRepresentation φ).range
    RelativeTracialIsomorphismApprox (traceGNSState φ) (N.comap M.toStarSubalgebra.subtype)
      (Q.comap M.toStarSubalgebra.subtype) ↔
    RelativeVectorIsomorphismApprox (traceHilbertInclusion (faithfulTraceOfState φ) 1)
      M.toStarSubalgebra N Q hNM :=
  relativeTracialIsomorphismApprox_iff_vector _ _ _ (fun _ => rfl) N Q hNM

theorem traceGNS_relativeTracialIsomorphismApproxWithImplementation_iff_vector
    {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (φ : FaithfulTracialState B)
    (N Q E : StarSubalgebra ℂ (TraceHilbert (faithfulTraceOfState φ) →L[ℂ]
      TraceHilbert (faithfulTraceOfState φ)))
    (hNM : N ≤ (operatorBicommutant (traceHilbertRepresentation φ).range).toStarSubalgebra) :
    let M := operatorBicommutant (traceHilbertRepresentation φ).range
    RelativeTracialIsomorphismApproxWithImplementation (traceGNSState φ)
      (N.comap M.toStarSubalgebra.subtype)
      (Q.comap M.toStarSubalgebra.subtype) (E.comap M.toStarSubalgebra.subtype) ↔
    RelativeVectorIsomorphismApproxWithImplementation
      (traceHilbertInclusion (faithfulTraceOfState φ) 1)
      M.toStarSubalgebra N Q E hNM :=
  relativeTracialIsomorphismApproxWithImplementation_iff_vector _ _ _ (fun _ => rfl) N Q E hNM

end CStarAbsorption
