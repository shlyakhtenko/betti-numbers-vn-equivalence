import CStarAbsorption.JointAbsorptionSequence

/-! Transport of the full relative C*-sequence through a completed star isomorphism. -/
namespace CStarAbsorption
open Complementation Filter
open scoped Topology CStarAlgebra
set_option maxHeartbeats 800000

theorem jointSequence_transport_cstar {ι : Type} {i : ι}
    (d : FreeGroupJointSequence i) {C : Type*} [CStarAlgebra C]
    (e : extensionAlgebra (FreeGroup ι) ≃⋆ₐ[ℂ] C)
    (τ : C → ℂ) (hτ : ∀ x, τ (e x) = extensionState (FreeGroup ι) x) :
    ∃ Φ : ℕ → reducedGroupAlgebra (FreeGroup ι) ≃⋆ₐ[ℂ] C,
    ∃ U : ℕ → C,
      (∀ n a, τ (Φ n a) = canonicalTrace (FreeGroup ι) a) ∧
      (∀ n a, reducedInclusion (FreeGroup ι) a ∈ freeGroupFixedCStar i →
        Φ n a = e (reducedInclusion (FreeGroup ι) a)) ∧
      (∀ a, Tendsto (fun n => Φ n a) atTop (𝓝 (e (reducedInclusion (FreeGroup ι) a)))) ∧
      (∀ n, star (U n) * U n = 1 ∧ U n * star (U n) = 1) ∧
      Tendsto U atTop (𝓝 1) ∧
      (∀ n a, reducedInclusion (FreeGroup ι) a ∈ freeGroupCyclicCStar i →
        Φ n a = U n * e (reducedInclusion (FreeGroup ι) a) * star (U n)) := by
  refine ⟨fun n => (d.cstarIso n).trans e, fun n => e (d.implementing n), ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n a
    exact (hτ _).trans (d.trace_preserving n a)
  · intro n a ha
    exact congrArg e (d.cstar_fixed n a ha)
  · intro a
    exact (map_continuous e).continuousAt.tendsto.comp (d.cstar_tendsto a)
  · intro n
    constructor
    · simpa only [map_mul, map_star, map_one] using congrArg e (d.unitary_identities n).1
    · simpa only [map_mul, map_star, map_one] using congrArg e (d.unitary_identities n).2
  · simpa only [map_one] using (map_continuous e).continuousAt.tendsto.comp d.implementing_tendsto
  · intro n a ha
    simpa only [map_mul, map_star] using congrArg e (d.cstar_inner n a ha)

end CStarAbsorption
