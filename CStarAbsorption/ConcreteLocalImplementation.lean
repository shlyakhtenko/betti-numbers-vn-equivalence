import CStarAbsorption.ConcreteLocalUnitary
import CStarAbsorption.UnitaryImplementation

/-! # Local implementation of the actual flow on commutator-domain elements -/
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

theorem concreteFlow_local_implementation (H : extensionAlgebra G) (hH : star H = -H)
    (U : ℝ → extensionAlgebra G) (ε : ℝ) (hε : 0 < ε) (hU0 : U 0 = 1)
    (hU : ∀ t ∈ Set.Ioo (-ε) ε,
      HasDerivAt U (concreteGlobalMap G ρ δ ξ hreal hconj hρ r hsum hr t H * U t) t)
    (a : ConcreteExtensionCore G ρ)
    (ha : concreteCoreIsometry G ρ (concreteCoreDerivation G ρ δ ξ hreal hconj a) =
      H * (a : extensionAlgebra G) - (a : extensionAlgebra G) * H)
    (t : ℝ) (ht : t ∈ Set.Ioo (-ε) ε) :
    concreteGlobalMap G ρ δ ξ hreal hconj hρ r hsum hr t a = U t * a * star (U t) := by
  apply unitaryConjugation_eq_trajectory
    (fun s => concreteGlobalMap G ρ δ ξ hreal hconj hρ r hsum hr s H) U
    (fun s => concreteGlobalMap G ρ δ ξ hreal hconj hρ r hsum hr s a)
    (a : extensionAlgebra G) ε hε ‖H‖₊ _ _ hU0 _ hU _ t ht
  · intro s
    exact (concreteGlobalMap_norm G ρ δ ξ hreal hconj hρ r hsum hr s H).le
  · intro s
    rw [← map_star, hH, map_neg]
  · exact congrArg (fun f : extensionAlgebra G →⋆ₐ[ℂ] extensionAlgebra G => f a)
      (concreteGlobalMap_zero G ρ δ ξ hreal hconj hρ r hsum hr)
  · intro s _
    simpa only [ha, map_sub, map_mul] using
      concreteGlobalMap_hasDerivAt G ρ δ ξ hreal hconj hρ r hsum hr a s

theorem concreteFlow_local_implementation_closure (H : extensionAlgebra G) (hH : star H = -H)
    (U : ℝ → extensionAlgebra G) (ε : ℝ) (hε : 0 < ε) (hU0 : U 0 = 1)
    (hU : ∀ t ∈ Set.Ioo (-ε) ε,
      HasDerivAt U (concreteGlobalMap G ρ δ ξ hreal hconj hρ r hsum hr t H * U t) t)
    (s : Set (ConcreteExtensionCore G ρ))
    (hs : ∀ a ∈ s, concreteCoreIsometry G ρ (concreteCoreDerivation G ρ δ ξ hreal hconj a) =
      H * (a : extensionAlgebra G) - (a : extensionAlgebra G) * H)
    (t : ℝ) (ht : t ∈ Set.Ioo (-ε) ε) :
    Set.EqOn (concreteGlobalMap G ρ δ ξ hreal hconj hρ r hsum hr t)
      (fun b => U t * b * star (U t))
      (closure ((fun a : ConcreteExtensionCore G ρ => (a : extensionAlgebra G)) '' s)) := by
  have he : Set.EqOn (concreteGlobalMap G ρ δ ξ hreal hconj hρ r hsum hr t)
      (fun b => U t * b * star (U t))
      ((fun a : ConcreteExtensionCore G ρ => (a : extensionAlgebra G)) '' s) := by
    rintro b ⟨a, ha, rfl⟩
    exact concreteFlow_local_implementation G ρ δ ξ hreal hconj hρ r hsum hr
      H hH U ε hε hU0 hU a (hs a ha) t ht
  exact he.closure
    (concreteGlobalMap_isometry G ρ δ ξ hreal hconj hρ r hsum hr t).continuous
    ((continuous_const.mul continuous_id).mul continuous_const)

theorem concreteFlow_local_implementation_exists (H : extensionAlgebra G) (hH : star H = -H) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ U : ℝ → extensionAlgebra G, U 0 = 1 ∧
      ∀ t ∈ Set.Ioo (-ε) ε,
        HasDerivAt U (concreteGlobalMap G ρ δ ξ hreal hconj hρ r hsum hr t H * U t) t ∧
        star (U t) * U t = 1 ∧ U t * star (U t) = 1 ∧ ‖U t - 1‖ ≤ |t| * ‖H‖ ∧
        ∀ s : Set (ConcreteExtensionCore G ρ),
          (∀ a ∈ s, concreteCoreIsometry G ρ (concreteCoreDerivation G ρ δ ξ hreal hconj a) =
            H * (a : extensionAlgebra G) - (a : extensionAlgebra G) * H) →
          Set.EqOn (concreteGlobalMap G ρ δ ξ hreal hconj hρ r hsum hr t)
            (fun b => U t * b * star (U t))
            (closure ((fun a : ConcreteExtensionCore G ρ => (a : extensionAlgebra G)) '' s)) := by
  obtain ⟨ε, hε, U, hU0, hU⟩ := concreteFlow_local_unitary_exists G ρ δ ξ hreal hconj hρ r hsum hr H hH
  refine ⟨ε, hε, U, hU0, ?_⟩
  intro t ht
  refine ⟨(hU t ht).1, (hU t ht).2.1, (hU t ht).2.2.1, (hU t ht).2.2.2, ?_⟩
  intro s hs
  exact concreteFlow_local_implementation_closure G ρ δ ξ hreal hconj hρ r hsum hr
    H hH U ε hε hU0 (fun u hu => (hU u hu).1) s hs t ht

end CStarAbsorption
