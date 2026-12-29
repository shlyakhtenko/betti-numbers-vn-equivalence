import CStarAbsorption.ModelRealization

/-! Factor and state formulas for the completed free-realization comparison. -/
namespace CStarAbsorption
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

variable (G : Type) [Group G]
    {B K : Type*} [Ring B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (g : ∀ b, ModelFactor G b →⋆ₐ[ℂ] B) (ψ : B →ₗ[ℂ] ℂ)
    (hψ : ψ 1 = 1)
    (hm : ∀ b a, ψ (g b a) = modelFactorState G b a)
    (hg : FreeFactorFamily (fun b => (g b).range.toSubalgebra) ψ)
    (hfaith : ∀ b, ψ (star b * b) = 0 ↔ b = 0)
    (σ : B →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ξ : K)
    (hstate : ∀ b, inner ℂ Ξ (σ b Ξ) = ψ b)
    (hcyclic : DenseRange (cyclicEvaluation
      (σ.comp (StarAlgebra.adjoin ℂ {a | ∃ b, a ∈ (g b).range}).subtype).toAlgHom Ξ))

theorem modelFreeClosureEquiv_factor (b : Bool) (a : ModelFactor G b) :
    (modelFreeClosureEquiv G g ψ hψ hm hg hfaith σ Ξ hstate hcyclic
      (modelFactorInclusion G b a) : K →L[ℂ] K) = σ (g b a) := by
  unfold modelFreeClosureEquiv
  simp only [StarAlgEquiv.trans_apply, starSubalgebraCongr_apply]
  apply freePairedClosureEquiv_evaluation
    (p := pairedFactorElement (modelFactorInclusion G) g b a)
  rw [starSubalgebraCongr_symm_apply]
  rfl

theorem modelFreeClosureEquiv_state (x : extensionAlgebra G) :
    inner ℂ Ξ ((modelFreeClosureEquiv G g ψ hψ hm hg hfaith σ Ξ hstate hcyclic x :
      K →L[ℂ] K) Ξ) = extensionState G x := by
  unfold modelFreeClosureEquiv
  simp only [StarAlgEquiv.trans_apply, starSubalgebraCongr_apply]
  rw [freePairedClosureEquiv_state, starSubalgebraCongr_symm_apply]
  rfl

theorem modelFreeClosureEquiv_reduced (a : reducedGroupAlgebra G) :
    (modelFreeClosureEquiv G g ψ hψ hm hg hfaith σ Ξ hstate hcyclic
      (reducedInclusion G a) : K →L[ℂ] K) = σ (g true a) :=
  modelFreeClosureEquiv_factor G g ψ hψ hm hg hfaith σ Ξ hstate hcyclic true a

theorem modelFreeClosureEquiv_semicircle (f : C(SemicircleInterval, ℂ)) :
    (modelFreeClosureEquiv G g ψ hψ hm hg hfaith σ Ξ hstate hcyclic
      (semicircularInclusion G f) : K →L[ℂ] K) = σ (g false f) :=
  modelFreeClosureEquiv_factor G g ψ hψ hm hg hfaith σ Ξ hstate hcyclic false f

end CStarAbsorption
