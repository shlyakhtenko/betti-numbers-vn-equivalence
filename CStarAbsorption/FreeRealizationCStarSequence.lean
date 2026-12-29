import CStarAbsorption.JointSequenceTransport
import CStarAbsorption.ModelRealizationFormulas

/-! Relative C*-absorption in a faithful free cyclic realization of the model factors. -/
namespace CStarAbsorption
open Complementation Filter
open scoped Topology CStarAlgebra
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

noncomputable abbrev freeRealizationClosure {G : Type} [Group G]
    {B K : Type*} [Ring B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (g : ∀ b, ModelFactor G b →⋆ₐ[ℂ] B) (σ : B →⋆ₐ[ℂ] (K →L[ℂ] K)) :=
  (σ.comp (StarAlgebra.adjoin ℂ {a | ∃ b, a ∈ (g b).range}).subtype).range.topologicalClosure

noncomputable abbrev freeRealizationCStarAlgebra {G : Type} [Group G]
    {B K : Type*} [Ring B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (g : ∀ b, ModelFactor G b →⋆ₐ[ℂ] B) (σ : B →⋆ₐ[ℂ] (K →L[ℂ] K)) :
    CStarAlgebra (freeRealizationClosure g σ) where

attribute [instance] freeRealizationCStarAlgebra

variable {ι : Type} [DecidableEq ι] [Countable ι]
    {B K : Type*} [Ring B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (g : ∀ b, ModelFactor (FreeGroup ι) b →⋆ₐ[ℂ] B) (ψ : B →ₗ[ℂ] ℂ)
    (hψ : ψ 1 = 1)
    (hm : ∀ b a, ψ (g b a) = modelFactorState (FreeGroup ι) b a)
    (hg : FreeFactorFamily (fun b => (g b).range.toSubalgebra) ψ)
    (hfaith : ∀ b, ψ (star b * b) = 0 ↔ b = 0)
    (σ : B →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ξ : K)
    (hstate : ∀ b, inner ℂ Ξ (σ b Ξ) = ψ b)
    (hcyclic : DenseRange (cyclicEvaluation
      (σ.comp (StarAlgebra.adjoin ℂ {a | ∃ b, a ∈ (g b).range}).subtype).toAlgHom Ξ))


theorem freeRealization_cstar_sequence (i j : ι) (hij : i ≠ j) :
    let e := modelFreeClosureEquiv (FreeGroup ι) g ψ hψ hm hg hfaith σ Ξ hstate hcyclic
    let τ : freeRealizationClosure g σ → ℂ := fun x => inner ℂ Ξ (x.val Ξ)
    ∃ Φ : ℕ → reducedGroupAlgebra (FreeGroup ι) ≃⋆ₐ[ℂ] (freeRealizationClosure g σ),
    ∃ U : ℕ → (freeRealizationClosure g σ),
      (∀ n a, τ (Φ n a) = canonicalTrace (FreeGroup ι) a) ∧
      (∀ n a, reducedInclusion (FreeGroup ι) a ∈ freeGroupFixedCStar i →
        Φ n a = e (reducedInclusion (FreeGroup ι) a)) ∧
      (∀ a, Tendsto (fun n => Φ n a) atTop (𝓝 (e (reducedInclusion (FreeGroup ι) a)))) ∧
      (∀ n, star (U n) * U n = 1 ∧ U n * star (U n) = 1) ∧
      Tendsto U atTop (𝓝 1) ∧
      (∀ n a, reducedInclusion (FreeGroup ι) a ∈ freeGroupCyclicCStar i →
        Φ n a = U n * e (reducedInclusion (FreeGroup ι) a) * star (U n)) := by
  dsimp only
  exact jointSequence_transport_cstar (freeGroupJointSequence i j hij)
    (modelFreeClosureEquiv (FreeGroup ι) g ψ hψ hm hg hfaith σ Ξ hstate hcyclic)
    (fun x : freeRealizationClosure g σ => inner ℂ Ξ (x.val Ξ))
    (modelFreeClosureEquiv_state (FreeGroup ι) g ψ hψ hm hg hfaith σ Ξ hstate hcyclic)

end CStarAbsorption
