import CStarAbsorption.ConcreteFlowDerivative
import Mathlib.Analysis.Calculus.MeanValue

/-! # Global displacement estimates and fixed core elements -/
namespace CStarAbsorption
open Complementation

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

theorem concreteGlobalMap_norm (t : ℝ) (a : extensionAlgebra G) :
    ‖concreteGlobalMap G ρ δ ξ hreal hconj hρ r hsum hr t a‖ = ‖a‖ := by
  simpa only [map_zero, dist_zero_right] using
    (concreteGlobalMap_isometry G ρ δ ξ hreal hconj hρ r hsum hr t).dist_eq a 0

theorem concreteGlobalMap_displacement_between (a : ConcreteExtensionCore G ρ) (s t : ℝ) :
    ‖concreteGlobalMap G ρ δ ξ hreal hconj hρ r hsum hr t a -
      concreteGlobalMap G ρ δ ξ hreal hconj hρ r hsum hr s a‖ ≤
      ‖concreteCoreDerivation G ρ δ ξ hreal hconj a‖ * |t - s| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.univ) (x := s) (y := t)
    (fun u _ => (concreteGlobalMap_hasDerivAt G ρ δ ξ hreal hconj hρ r hsum hr a u).hasDerivWithinAt)
    (C := ‖concreteCoreDerivation G ρ δ ξ hreal hconj a‖)
    (fun u _ => ?_) (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (Set.mem_univ s) (Set.mem_univ t)
  · simpa only [Real.norm_eq_abs] using h
  · rw [concreteGlobalMap_norm, LinearIsometry.norm_map]

theorem concreteGlobalMap_displacement (a : ConcreteExtensionCore G ρ) (t : ℝ) :
    ‖concreteGlobalMap G ρ δ ξ hreal hconj hρ r hsum hr t a - (a : extensionAlgebra G)‖ ≤
      |t| * ‖concreteCoreDerivation G ρ δ ξ hreal hconj a‖ := by
  have h := concreteGlobalMap_displacement_between G ρ δ ξ hreal hconj hρ r hsum hr a 0 t
  rw [concreteGlobalMap_zero] at h
  simpa only [sub_zero, mul_comm] using h

theorem concreteGlobalMap_fixed (a : ConcreteExtensionCore G ρ)
    (ha : concreteCoreDerivation G ρ δ ξ hreal hconj a = 0) (t : ℝ) :
    concreteGlobalMap G ρ δ ξ hreal hconj hρ r hsum hr t a = (a : extensionAlgebra G) := by
  have h := concreteGlobalMap_displacement G ρ δ ξ hreal hconj hρ r hsum hr a t
  rw [ha, norm_zero, mul_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

end CStarAbsorption
