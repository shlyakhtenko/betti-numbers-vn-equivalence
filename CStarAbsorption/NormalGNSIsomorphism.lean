import CStarAbsorption.NormalGNSAAP
import CStarAbsorption.TracialVectorIsomorphism
import CStarAbsorption.SeparableGNSCharacterizations

/-! Nearby-isomorphism transport and original tracial characterizations with explicit separability. -/
namespace CStarAbsorption
open Filter
open scoped Topology ComplexOrder
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

def FaithfulGNSIsomorphismApprox (τ : FaithfulTracialState B)
    (P Q : StarSubalgebra ℂ B) : Prop :=
  RelativeVectorIsomorphismApprox (traceHilbertInclusion (faithfulTraceOfState τ) 1)
    (faithfulGNSAmbient τ) (faithfulGNSAlgebra τ P) (faithfulGNSAlgebra τ Q)
    (representedBicommutant_le_ambient (traceHilbertRepresentation τ) P)

def FaithfulGNSIsomorphismApproxWithImplementation (τ : FaithfulTracialState B)
    (P Q E : StarSubalgebra ℂ B) : Prop :=
  RelativeVectorIsomorphismApproxWithImplementation
    (traceHilbertInclusion (faithfulTraceOfState τ) 1)
    (faithfulGNSAmbient τ) (faithfulGNSAlgebra τ P) (faithfulGNSAlgebra τ Q)
    (faithfulGNSAlgebra τ E)
    (representedBicommutant_le_ambient (traceHilbertRepresentation τ) P)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local instance (V : VonNeumannAlgebra H) :
    IsClosed (V.toStarSubalgebra : Set (H →L[ℂ] H)) := vonNeumann_norm_isClosed V
local instance (V : VonNeumannAlgebra H) : StarOrderedRing V.toStarSubalgebra :=
  vonNeumannStarOrderedRing V

theorem normalGNS_relativeTracialIsomorphismApprox_iff (V : VonNeumannAlgebra H)
    (τ : FaithfulTracialState V.toStarSubalgebra)
    (hnormal : ∀ (T : ℕ → V.toStarSubalgebra) (S : V.toStarSubalgebra),
      (∀ m, 0 ≤ T m) → Monotone T → IsLUB (Set.range T) S →
      Tendsto (fun m => τ.positiveMap (T m)) atTop (𝓝 (τ.positiveMap S)))
    (P Q : VonNeumannAlgebra H) :
    RelativeTracialIsomorphismApprox τ (P.toStarSubalgebra.comap V.toStarSubalgebra.subtype)
      (Q.toStarSubalgebra.comap V.toStarSubalgebra.subtype) ↔
    FaithfulGNSIsomorphismApprox τ (P.toStarSubalgebra.comap V.toStarSubalgebra.subtype)
      (Q.toStarSubalgebra.comap V.toStarSubalgebra.subtype) := by
  let M := operatorBicommutant (traceHilbertRepresentation τ).range
  letI := vonNeumann_norm_isClosed M
  letI := vonNeumannStarOrderedRing M
  have h := relativeTracialIsomorphismApprox_transport_iff (traceGNSNormalEquiv V τ hnormal)
    τ (traceGNSState τ) (traceGNSNormalEquiv_state V τ hnormal)
    (P.toStarSubalgebra.comap V.toStarSubalgebra.subtype)
    (Q.toStarSubalgebra.comap V.toStarSubalgebra.subtype)
  change RelativeTracialIsomorphismApprox τ _ _ ↔
    RelativeTracialIsomorphismApprox (traceGNSState τ)
      ((P.toStarSubalgebra.comap V.toStarSubalgebra.subtype).map (traceGNSInclusion τ))
      ((Q.toStarSubalgebra.comap V.toStarSubalgebra.subtype).map (traceGNSInclusion τ)) at h
  exact h.trans ((Iff.of_eq (congrArg₂ (RelativeTracialIsomorphismApprox (traceGNSState τ))
    (normalGNSSubalgebra_map_inclusion V τ hnormal P)
    (normalGNSSubalgebra_map_inclusion V τ hnormal Q))).trans
      (traceGNS_relativeTracialIsomorphismApprox_iff_vector τ
        (faithfulGNSAlgebra τ (P.toStarSubalgebra.comap V.toStarSubalgebra.subtype))
        (faithfulGNSAlgebra τ (Q.toStarSubalgebra.comap V.toStarSubalgebra.subtype))
        (representedBicommutant_le_ambient (traceHilbertRepresentation τ)
          (P.toStarSubalgebra.comap V.toStarSubalgebra.subtype))))

theorem normalGNS_relativeTracialIsomorphismApproxWithImplementation_iff (V : VonNeumannAlgebra H)
    (τ : FaithfulTracialState V.toStarSubalgebra)
    (hnormal : ∀ (T : ℕ → V.toStarSubalgebra) (S : V.toStarSubalgebra),
      (∀ m, 0 ≤ T m) → Monotone T → IsLUB (Set.range T) S →
      Tendsto (fun m => τ.positiveMap (T m)) atTop (𝓝 (τ.positiveMap S)))
    (P Q E : VonNeumannAlgebra H) :
    RelativeTracialIsomorphismApproxWithImplementation τ
      (P.toStarSubalgebra.comap V.toStarSubalgebra.subtype)
      (Q.toStarSubalgebra.comap V.toStarSubalgebra.subtype)
      (E.toStarSubalgebra.comap V.toStarSubalgebra.subtype) ↔
    FaithfulGNSIsomorphismApproxWithImplementation τ
      (P.toStarSubalgebra.comap V.toStarSubalgebra.subtype)
      (Q.toStarSubalgebra.comap V.toStarSubalgebra.subtype)
      (E.toStarSubalgebra.comap V.toStarSubalgebra.subtype) := by
  let M := operatorBicommutant (traceHilbertRepresentation τ).range
  letI := vonNeumann_norm_isClosed M
  letI := vonNeumannStarOrderedRing M
  have h := relativeTracialIsomorphismApproxWithImplementation_transport_iff
    (traceGNSNormalEquiv V τ hnormal)
    τ (traceGNSState τ) (traceGNSNormalEquiv_state V τ hnormal)
    (P.toStarSubalgebra.comap V.toStarSubalgebra.subtype)
    (Q.toStarSubalgebra.comap V.toStarSubalgebra.subtype)
    (E.toStarSubalgebra.comap V.toStarSubalgebra.subtype)
  change RelativeTracialIsomorphismApproxWithImplementation τ _ _ _ ↔
    RelativeTracialIsomorphismApproxWithImplementation (traceGNSState τ)
      ((P.toStarSubalgebra.comap V.toStarSubalgebra.subtype).map (traceGNSInclusion τ))
      ((Q.toStarSubalgebra.comap V.toStarSubalgebra.subtype).map (traceGNSInclusion τ))
      ((E.toStarSubalgebra.comap V.toStarSubalgebra.subtype).map (traceGNSInclusion τ)) at h
  have hPQ := congrArg₂ (RelativeTracialIsomorphismApproxWithImplementation (traceGNSState τ))
    (normalGNSSubalgebra_map_inclusion V τ hnormal P)
    (normalGNSSubalgebra_map_inclusion V τ hnormal Q)
  exact h.trans ((Iff.of_eq (congrArg₂ (fun f E => f E) hPQ
    (normalGNSSubalgebra_map_inclusion V τ hnormal E))).trans
      (traceGNS_relativeTracialIsomorphismApproxWithImplementation_iff_vector τ
        (faithfulGNSAlgebra τ (P.toStarSubalgebra.comap V.toStarSubalgebra.subtype))
        (faithfulGNSAlgebra τ (Q.toStarSubalgebra.comap V.toStarSubalgebra.subtype))
        (faithfulGNSAlgebra τ (E.toStarSubalgebra.comap V.toStarSubalgebra.subtype))
        (representedBicommutant_le_ambient (traceHilbertRepresentation τ)
          (P.toStarSubalgebra.comap V.toStarSubalgebra.subtype))))

theorem normalTracialAAP_iff_nearbyIsomorphisms_of_separable_traceHilbert
    (V : VonNeumannAlgebra H) (τ : FaithfulTracialState V.toStarSubalgebra)
    (hnormal : ∀ (T : ℕ → V.toStarSubalgebra) (S : V.toStarSubalgebra),
      (∀ m, 0 ≤ T m) → Monotone T → IsLUB (Set.range T) S →
      Tendsto (fun m => τ.positiveMap (T m)) atTop (𝓝 (τ.positiveMap S)))
    [TopologicalSpace.SeparableSpace (TraceHilbert (faithfulTraceOfState τ))]
    (P Q : VonNeumannAlgebra H) (hQP : Q ≤ P) :
    RelativeTracialAAP τ (P.toStarSubalgebra.comap V.toStarSubalgebra.subtype)
      (Q.toStarSubalgebra.comap V.toStarSubalgebra.subtype) ↔
    RelativeTracialIsomorphismApprox τ (P.toStarSubalgebra.comap V.toStarSubalgebra.subtype)
      (Q.toStarSubalgebra.comap V.toStarSubalgebra.subtype) := by
  exact (normalGNS_relativeTracialAAP_iff V τ hnormal P Q).trans
    ((traceGNS_separable_AAP_iff_nearbyIsomorphisms τ
      (operatorBicommutant ((P.toStarSubalgebra.comap V.toStarSubalgebra.subtype).map
        (traceHilbertRepresentation τ)))
      (representedBicommutant_le_ambient (traceHilbertRepresentation τ)
        (P.toStarSubalgebra.comap V.toStarSubalgebra.subtype))
      (faithfulGNSAlgebra τ (Q.toStarSubalgebra.comap V.toStarSubalgebra.subtype))
      (representedBicommutant_mono (traceHilbertRepresentation τ) (fun _ ha => hQP ha))).trans
        (normalGNS_relativeTracialIsomorphismApprox_iff V τ hnormal P Q).symm)

theorem normalTracialAAPWithImplementation_iff_nearbyIsomorphisms_of_separable_traceHilbert
    (V : VonNeumannAlgebra H) (τ : FaithfulTracialState V.toStarSubalgebra)
    (hnormal : ∀ (T : ℕ → V.toStarSubalgebra) (S : V.toStarSubalgebra),
      (∀ m, 0 ≤ T m) → Monotone T → IsLUB (Set.range T) S →
      Tendsto (fun m => τ.positiveMap (T m)) atTop (𝓝 (τ.positiveMap S)))
    [TopologicalSpace.SeparableSpace (TraceHilbert (faithfulTraceOfState τ))]
    (P Q E : VonNeumannAlgebra H) (hQP : Q ≤ P) (hEP : E ≤ P) :
    RelativeTracialAAPWithImplementation τ (P.toStarSubalgebra.comap V.toStarSubalgebra.subtype)
      (Q.toStarSubalgebra.comap V.toStarSubalgebra.subtype)
      (E.toStarSubalgebra.comap V.toStarSubalgebra.subtype) ↔
    RelativeTracialIsomorphismApproxWithImplementation τ
      (P.toStarSubalgebra.comap V.toStarSubalgebra.subtype)
      (Q.toStarSubalgebra.comap V.toStarSubalgebra.subtype)
      (E.toStarSubalgebra.comap V.toStarSubalgebra.subtype) := by
  exact (normalGNS_relativeTracialAAPWithImplementation_iff V τ hnormal P Q E).trans
    ((traceGNS_separable_AAPWithImplementation_iff_nearbyIsomorphisms τ
      (operatorBicommutant ((P.toStarSubalgebra.comap V.toStarSubalgebra.subtype).map
        (traceHilbertRepresentation τ)))
      (representedBicommutant_le_ambient (traceHilbertRepresentation τ)
        (P.toStarSubalgebra.comap V.toStarSubalgebra.subtype))
      (faithfulGNSAlgebra τ (Q.toStarSubalgebra.comap V.toStarSubalgebra.subtype))
      (faithfulGNSAlgebra τ (E.toStarSubalgebra.comap V.toStarSubalgebra.subtype))
      (representedBicommutant_mono (traceHilbertRepresentation τ) (fun _ ha => hQP ha))
      (representedBicommutant_mono (traceHilbertRepresentation τ) (fun _ ha => hEP ha))).trans
        (normalGNS_relativeTracialIsomorphismApproxWithImplementation_iff V τ hnormal P Q E).symm)

end CStarAbsorption
