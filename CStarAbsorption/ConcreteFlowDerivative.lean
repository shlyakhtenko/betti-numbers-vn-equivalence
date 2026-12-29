import CStarAbsorption.ConcreteFlowContinuity
import CStarAbsorption.SeriesDerivative

/-! # Generator identity at zero for the concrete flow -/
namespace CStarAbsorption
open Complementation
open scoped Topology

variable (G : Type) [Group G]
variable {A : Type} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
variable (ρ : A →⋆ₐ[ℂ] reducedGroupAlgebra G) (δ : CoarseDerivation A) (ξ : A)
  (hreal : coarseDerivationIsReal A δ)
  (hconj : IsCoarseConjugateVariable A ((canonicalTrace G).toLinearMap.comp ρ.toLinearMap) δ ξ)

variable (hρ : DenseRange ρ)

variable (r : ℝ)
variable (hsum : ∀ a : ConcreteExtensionCore G ρ, ∀ z : ℂ, ‖z‖ < r →
  Summable (fun j => ‖(z ^ j / (j.factorial : ℂ)) •
    (concreteCoreDerivation G ρ δ ξ hreal hconj : _ → _)^[j] a‖))

variable (hr : 0 < r)

theorem concreteGlobalMap_hasDerivAt_zero (a : ConcreteExtensionCore G ρ) :
    HasDerivAt (fun t : ℝ => concreteGlobalMap G ρ δ ξ hreal hconj hρ r hsum hr t
      (a : extensionAlgebra G))
      (concreteCoreIsometry G ρ (concreteCoreDerivation G ρ δ ξ hreal hconj a)) 0 := by
  have hd := ambientDerivationSeries_hasRealDerivAt_zero
    (concreteCoreDerivation G ρ δ ξ hreal hconj) (concreteCoreIsometry G ρ) a r hr (hsum a)
  apply hd.congr_of_eventuallyEq
  have hn : ∀ᶠ t : ℝ in 𝓝 0, |t| < r :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using hr)
  filter_upwards [hn] with t ht
  rw [concreteGlobalMap_local G ρ δ ξ hreal hconj hρ r hsum hr t ht]
  exact concreteRadiusMap_apply G ρ δ ξ hreal hconj hρ r hsum t ht a

theorem concreteGlobalMap_hasDerivAt (a : ConcreteExtensionCore G ρ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => concreteGlobalMap G ρ δ ξ hreal hconj hρ r hsum hr s
      (a : extensionAlgebra G))
      (concreteGlobalMap G ρ δ ξ hreal hconj hρ r hsum hr t
        (concreteCoreIsometry G ρ (concreteCoreDerivation G ρ δ ξ hreal hconj a))) t := by
  let Fℂ : extensionAlgebra G →L[ℂ] extensionAlgebra G :=
    { (concreteGlobalMap G ρ δ ξ hreal hconj hρ r hsum hr t).toLinearMap with
      cont := (concreteGlobalMap_isometry G ρ δ ξ hreal hconj hρ r hsum hr t).continuous }
  let F := Fℂ.restrictScalars ℝ
  have hz : HasDerivAt (fun s : ℝ => concreteGlobalMap G ρ δ ξ hreal hconj hρ r hsum hr
      (s - t) (a : extensionAlgebra G))
      (concreteCoreIsometry G ρ (concreteCoreDerivation G ρ δ ξ hreal hconj a)) t := by
    simpa only [one_smul] using
      (concreteGlobalMap_hasDerivAt_zero G ρ δ ξ hreal hconj hρ r hsum hr a).scomp_of_eq t
        ((hasDerivAt_id t).sub_const t) (by simp)
  have hd := F.hasFDerivAt.comp_hasDerivAt t hz
  apply hd.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro s
  have h := concreteGlobalMap_add G ρ δ ξ hreal hconj hρ r hsum hr t (s - t)
  have he : t + (s - t) = s := by ring
  rw [he] at h
  exact congrArg (fun f : extensionAlgebra G →⋆ₐ[ℂ] extensionAlgebra G => f a) h

end CStarAbsorption
