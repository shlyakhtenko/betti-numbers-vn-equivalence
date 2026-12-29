import CStarAbsorption.ConcreteRadiusFlow
import CStarAbsorption.LocalFlowSubdivision

/-! # Global algebraic flow from the concrete local series -/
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

include hr in
theorem concreteRadiusMap_zero_hom :
    concreteRadiusMap G ρ δ ξ hreal hconj hρ r hsum 0 = 1 := by
  apply DFunLike.ext
  intro a
  exact concreteRadiusMap_zero G ρ δ ξ hreal hconj hρ r hsum hr a

theorem concreteRadiusMap_add_hom (s t : ℝ) (hst : |s| + |t| < r) :
    concreteRadiusMap G ρ δ ξ hreal hconj hρ r hsum (s + t) =
      concreteRadiusMap G ρ δ ξ hreal hconj hρ r hsum s *
        concreteRadiusMap G ρ δ ξ hreal hconj hρ r hsum t := by
  apply DFunLike.ext
  intro a
  have h := concreteRadiusMap_comp G ρ δ ξ hreal hconj hρ r hsum t s
    (by simpa only [add_comm] using hst) a
  simpa only [add_comm] using h.symm

noncomputable def concreteGlobalMap (t : ℝ) :
    extensionAlgebra G →⋆ₐ[ℂ] extensionAlgebra G :=
  globalizeLocalFlow (concreteRadiusMap G ρ δ ξ hreal hconj hρ r hsum) r hr t

theorem concreteGlobalMap_add (s t : ℝ) :
    concreteGlobalMap G ρ δ ξ hreal hconj hρ r hsum hr (s + t) =
      concreteGlobalMap G ρ δ ξ hreal hconj hρ r hsum hr s *
        concreteGlobalMap G ρ δ ξ hreal hconj hρ r hsum hr t :=
  globalizeLocalFlow_add _ r hr (concreteRadiusMap_zero_hom G ρ δ ξ hreal hconj hρ r hsum hr)
    (concreteRadiusMap_add_hom G ρ δ ξ hreal hconj hρ r hsum) s t

theorem concreteGlobalMap_local (t : ℝ) (ht : |t| < r) :
    concreteGlobalMap G ρ δ ξ hreal hconj hρ r hsum hr t =
      concreteRadiusMap G ρ δ ξ hreal hconj hρ r hsum t :=
  globalizeLocalFlow_local _ r hr (concreteRadiusMap_zero_hom G ρ δ ξ hreal hconj hρ r hsum hr)
    (concreteRadiusMap_add_hom G ρ δ ξ hreal hconj hρ r hsum) t ht

theorem concreteGlobalMap_zero :
    concreteGlobalMap G ρ δ ξ hreal hconj hρ r hsum hr 0 = 1 :=
  globalizeLocalFlow_zero _ r hr (concreteRadiusMap_zero_hom G ρ δ ξ hreal hconj hρ r hsum hr)
    (concreteRadiusMap_add_hom G ρ δ ξ hreal hconj hρ r hsum)

theorem concreteGlobalMap_neg_cancel (t : ℝ) (a : extensionAlgebra G) :
    concreteGlobalMap G ρ δ ξ hreal hconj hρ r hsum hr (-t)
      (concreteGlobalMap G ρ δ ξ hreal hconj hρ r hsum hr t a) = a := by
  have h := globalizeLocalFlow_neg_mul
    (concreteRadiusMap G ρ δ ξ hreal hconj hρ r hsum) r hr
    (concreteRadiusMap_zero_hom G ρ δ ξ hreal hconj hρ r hsum hr)
    (concreteRadiusMap_add_hom G ρ δ ξ hreal hconj hρ r hsum) t
  exact congrArg (fun f : extensionAlgebra G →⋆ₐ[ℂ] extensionAlgebra G => f a) h

theorem concreteGlobalMap_cancel_neg (t : ℝ) (a : extensionAlgebra G) :
    concreteGlobalMap G ρ δ ξ hreal hconj hρ r hsum hr t
      (concreteGlobalMap G ρ δ ξ hreal hconj hρ r hsum hr (-t) a) = a := by
  simpa only [neg_neg] using concreteGlobalMap_neg_cancel G ρ δ ξ hreal hconj hρ r hsum hr (-t) a

noncomputable def concreteGlobalEquiv (t : ℝ) :
    extensionAlgebra G ≃⋆ₐ[ℂ] extensionAlgebra G :=
  StarAlgEquiv.ofBijective (concreteGlobalMap G ρ δ ξ hreal hconj hρ r hsum hr t)
    ⟨Function.LeftInverse.injective (concreteGlobalMap_neg_cancel G ρ δ ξ hreal hconj hρ r hsum hr t),
      fun a => ⟨concreteGlobalMap G ρ δ ξ hreal hconj hρ r hsum hr (-t) a,
        concreteGlobalMap_cancel_neg G ρ δ ξ hreal hconj hρ r hsum hr t a⟩⟩

theorem concreteGlobalMap_isometry (t : ℝ) :
    Isometry (concreteGlobalMap G ρ δ ξ hreal hconj hρ r hsum hr t) := by
  have hp (f : extensionAlgebra G →⋆ₐ[ℂ] extensionAlgebra G) (hf : Isometry (fun a : extensionAlgebra G => f a)) :
      ∀ n : ℕ, Isometry (fun a : extensionAlgebra G => (f ^ n) a) := by
    intro n
    induction n with
    | zero => exact isometry_id
    | succ n ih =>
      rw [pow_succ]
      exact ih.comp hf
  exact hp _ (concreteRadiusMap_isometry G ρ δ ξ hreal hconj hρ r hsum _) _

theorem concreteGlobalMap_trace (t : ℝ) (a : extensionAlgebra G) :
    extensionState G (concreteGlobalMap G ρ δ ξ hreal hconj hρ r hsum hr t a) =
      extensionState G a := by
  have hp (f : extensionAlgebra G →⋆ₐ[ℂ] extensionAlgebra G)
      (hf : ∀ b, extensionState G (f b) = extensionState G b) :
      ∀ n : ℕ, ∀ b, extensionState G ((f ^ n) b) = extensionState G b := by
    intro n
    induction n with
    | zero => intro b; rfl
    | succ n ih =>
      intro b
      rw [pow_succ]
      change extensionState G ((f ^ n) (f b)) = extensionState G b
      rw [ih, hf]
  exact hp _ (concreteRadiusMap_trace G ρ δ ξ hreal hconj hρ r hsum _) _ a

end CStarAbsorption
