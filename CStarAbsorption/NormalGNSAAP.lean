import CStarAbsorption.NormalGNSSubalgebra
import CStarAbsorption.TracialVectorAAP
import CStarAbsorption.FaithfulGNSAAP

/-! Exact local AAP transport from a normal tracial algebra to its actual GNS closure. -/
namespace CStarAbsorption
open Filter
open scoped Topology ComplexOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local instance (V : VonNeumannAlgebra H) :
    IsClosed (V.toStarSubalgebra : Set (H →L[ℂ] H)) := vonNeumann_norm_isClosed V
local instance (V : VonNeumannAlgebra H) : StarOrderedRing V.toStarSubalgebra :=
  vonNeumannStarOrderedRing V


theorem normalGNSSubalgebra_map_inclusion (V : VonNeumannAlgebra H) (τ : FaithfulTracialState V.toStarSubalgebra)
    (hnormal : ∀ (T : ℕ → V.toStarSubalgebra) (S : V.toStarSubalgebra),
      (∀ m, 0 ≤ T m) → Monotone T → IsLUB (Set.range T) S →
      Tendsto (fun m => τ.positiveMap (T m)) atTop (𝓝 (τ.positiveMap S)))
    (P : VonNeumannAlgebra H) :
    let ρ := traceHilbertRepresentation τ
    let f := traceGNSInclusion τ
    let S := P.toStarSubalgebra.comap V.toStarSubalgebra.subtype
    S.map f = (operatorBicommutant (S.map ρ)).toStarSubalgebra.comap
      (operatorBicommutant ρ.range).toStarSubalgebra.subtype := by
  have hi : Function.Injective (traceGNSInclusion τ) :=
    fun a b h => traceHilbertRepresentation_injective τ (congrArg Subtype.val h)
  exact SetLike.ext fun b => (traceGNSInclusion_surjective_of_normal V τ hnormal b).elim
    fun a ha => ha ▸ (hi.mem_set_image.trans (normalGNSSubalgebra_mem_iff V P τ hnormal a).symm)

theorem normalGNS_relativeTracialAAP_iff (V : VonNeumannAlgebra H) (τ : FaithfulTracialState V.toStarSubalgebra)
    (hnormal : ∀ (T : ℕ → V.toStarSubalgebra) (S : V.toStarSubalgebra),
      (∀ m, 0 ≤ T m) → Monotone T → IsLUB (Set.range T) S →
      Tendsto (fun m => τ.positiveMap (T m)) atTop (𝓝 (τ.positiveMap S)))
    (P Q : VonNeumannAlgebra H) :
    RelativeTracialAAP τ (P.toStarSubalgebra.comap V.toStarSubalgebra.subtype)
      (Q.toStarSubalgebra.comap V.toStarSubalgebra.subtype) ↔
    FaithfulGNSAAP τ (P.toStarSubalgebra.comap V.toStarSubalgebra.subtype)
      (Q.toStarSubalgebra.comap V.toStarSubalgebra.subtype) := by
  let M := operatorBicommutant (traceHilbertRepresentation τ).range
  letI := vonNeumann_norm_isClosed M
  letI := vonNeumannStarOrderedRing M
  have h := relativeTracialAAP_transport_iff (traceGNSNormalEquiv V τ hnormal)
    τ (traceGNSState τ) (traceGNSNormalEquiv_state V τ hnormal)
    (P.toStarSubalgebra.comap V.toStarSubalgebra.subtype)
    (Q.toStarSubalgebra.comap V.toStarSubalgebra.subtype)
  change RelativeTracialAAP τ _ _ ↔ RelativeTracialAAP (traceGNSState τ)
    ((P.toStarSubalgebra.comap V.toStarSubalgebra.subtype).map (traceGNSInclusion τ))
    ((Q.toStarSubalgebra.comap V.toStarSubalgebra.subtype).map (traceGNSInclusion τ)) at h
  exact h.trans ((Iff.of_eq (congrArg₂ (RelativeTracialAAP (traceGNSState τ))
    (normalGNSSubalgebra_map_inclusion V τ hnormal P)
    (normalGNSSubalgebra_map_inclusion V τ hnormal Q))).trans
      (traceGNS_relativeTracialAAP_iff_vector τ
        (faithfulGNSAlgebra τ (P.toStarSubalgebra.comap V.toStarSubalgebra.subtype))
        (faithfulGNSAlgebra τ (Q.toStarSubalgebra.comap V.toStarSubalgebra.subtype))))
theorem normalGNS_relativeTracialAAPWithImplementation_iff (V : VonNeumannAlgebra H) (τ : FaithfulTracialState V.toStarSubalgebra)
    (hnormal : ∀ (T : ℕ → V.toStarSubalgebra) (S : V.toStarSubalgebra),
      (∀ m, 0 ≤ T m) → Monotone T → IsLUB (Set.range T) S →
      Tendsto (fun m => τ.positiveMap (T m)) atTop (𝓝 (τ.positiveMap S)))
    (P Q E : VonNeumannAlgebra H) :
    RelativeTracialAAPWithImplementation τ (P.toStarSubalgebra.comap V.toStarSubalgebra.subtype)
      (Q.toStarSubalgebra.comap V.toStarSubalgebra.subtype)
      (E.toStarSubalgebra.comap V.toStarSubalgebra.subtype) ↔
    FaithfulGNSAAPWithImplementation τ (P.toStarSubalgebra.comap V.toStarSubalgebra.subtype)
      (Q.toStarSubalgebra.comap V.toStarSubalgebra.subtype)
      (E.toStarSubalgebra.comap V.toStarSubalgebra.subtype) := by
  let M := operatorBicommutant (traceHilbertRepresentation τ).range
  letI := vonNeumann_norm_isClosed M
  letI := vonNeumannStarOrderedRing M
  have h := relativeTracialAAPWithImplementation_transport_iff (traceGNSNormalEquiv V τ hnormal)
    τ (traceGNSState τ) (traceGNSNormalEquiv_state V τ hnormal)
    (P.toStarSubalgebra.comap V.toStarSubalgebra.subtype)
    (Q.toStarSubalgebra.comap V.toStarSubalgebra.subtype)
    (E.toStarSubalgebra.comap V.toStarSubalgebra.subtype)
  change RelativeTracialAAPWithImplementation τ _ _ _ ↔ RelativeTracialAAPWithImplementation (traceGNSState τ)
    ((P.toStarSubalgebra.comap V.toStarSubalgebra.subtype).map (traceGNSInclusion τ))
    ((Q.toStarSubalgebra.comap V.toStarSubalgebra.subtype).map (traceGNSInclusion τ))
    ((E.toStarSubalgebra.comap V.toStarSubalgebra.subtype).map (traceGNSInclusion τ)) at h
  have hPQ := congrArg₂ (RelativeTracialAAPWithImplementation (traceGNSState τ))
    (normalGNSSubalgebra_map_inclusion V τ hnormal P)
    (normalGNSSubalgebra_map_inclusion V τ hnormal Q)
  exact h.trans ((Iff.of_eq (congrArg₂ (fun f E => f E) hPQ
    (normalGNSSubalgebra_map_inclusion V τ hnormal E))).trans
      (traceGNS_relativeTracialAAPWithImplementation_iff_vector τ
        (faithfulGNSAlgebra τ (P.toStarSubalgebra.comap V.toStarSubalgebra.subtype))
        (faithfulGNSAlgebra τ (Q.toStarSubalgebra.comap V.toStarSubalgebra.subtype))
        (faithfulGNSAlgebra τ (E.toStarSubalgebra.comap V.toStarSubalgebra.subtype))))

end CStarAbsorption
