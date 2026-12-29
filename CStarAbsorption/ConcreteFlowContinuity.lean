import CStarAbsorption.ConcreteGlobalFlow
import CStarAbsorption.SeriesContinuity
import CStarAbsorption.IsometricFamilyContinuity

/-! # Strong continuity of the concrete global flow -/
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

theorem concreteGlobalMap_core_continuousAt_zero (a : ConcreteExtensionCore G ρ) :
    ContinuousAt (fun t : ℝ => concreteGlobalMap G ρ δ ξ hreal hconj hρ r hsum hr t
      (a : extensionAlgebra G)) 0 := by
  have hc := ambientDerivationSeries_continuousAt
    (concreteCoreDerivation G ρ δ ξ hreal hconj) (concreteCoreIsometry G ρ) a r
    (hsum a) 0 (by simpa using hr)
  have hc' : ContinuousAt (fun t : ℝ => ambientDerivationSeries
      (concreteCoreDerivation G ρ δ ξ hreal hconj) (concreteCoreIsometry G ρ) (t : ℂ) a) 0 :=
    hc.comp_of_eq (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))) (by simp)
  apply hc'.congr_of_eventuallyEq
  have hn : ∀ᶠ t : ℝ in 𝓝 0, |t| < r :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using hr)
  filter_upwards [hn] with t ht
  rw [concreteGlobalMap_local G ρ δ ξ hreal hconj hρ r hsum hr t ht]
  exact concreteRadiusMap_apply G ρ δ ξ hreal hconj hρ r hsum t ht a

theorem concreteGlobalMap_continuousAt_zero (a : extensionAlgebra G) :
    ContinuousAt (fun t : ℝ => concreteGlobalMap G ρ δ ξ hreal hconj hρ r hsum hr t a) 0 := by
  apply isometricFamily_continuousAt_of_dense (concreteExtensionEvaluation G ρ).range.subtype
    (concreteCore_inclusion_dense G ρ hρ)
    (fun t a => concreteGlobalMap G ρ δ ξ hreal hconj hρ r hsum hr t a)
    (concreteGlobalMap_isometry G ρ δ ξ hreal hconj hρ r hsum hr) 0 _ a
  exact concreteGlobalMap_core_continuousAt_zero G ρ δ ξ hreal hconj hρ r hsum hr

theorem concreteGlobalMap_continuous (a : extensionAlgebra G) :
    Continuous (fun t : ℝ => concreteGlobalMap G ρ δ ξ hreal hconj hρ r hsum hr t a) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hz : ContinuousAt (fun s : ℝ =>
      concreteGlobalMap G ρ δ ξ hreal hconj hρ r hsum hr (s - t) a) t :=
    (concreteGlobalMap_continuousAt_zero G ρ δ ξ hreal hconj hρ r hsum hr a).comp_of_eq
      (show Continuous (fun s : ℝ => s - t) from continuous_id.sub continuous_const).continuousAt (sub_self t)
  have hc := (concreteGlobalMap_isometry G ρ δ ξ hreal hconj hρ r hsum hr t).continuous.continuousAt.comp hz
  apply hc.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro s
  have h := concreteGlobalMap_add G ρ δ ξ hreal hconj hρ r hsum hr t (s - t)
  have he : t + (s - t) = s := by ring
  rw [he] at h
  exact congrArg (fun f : extensionAlgebra G →⋆ₐ[ℂ] extensionAlgebra G => f a) h

end CStarAbsorption
