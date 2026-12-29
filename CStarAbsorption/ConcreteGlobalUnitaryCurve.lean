import CStarAbsorption.ConcreteLocalImplementation
import CStarAbsorption.GlobalUnitaryODE
import CStarAbsorption.ConcreteInnerNorm

/-! # Global norm continuously differentiable unitary implementation -/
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

set_option maxHeartbeats 800000 in
theorem concreteFlow_global_unitary_curve_exists (H : extensionAlgebra G) (hH : star H = -H) :
    ∃ U : ℝ → extensionAlgebra G, U 0 = 1 ∧
      Continuous (fun t => concreteGlobalMap G ρ δ ξ hreal hconj hρ r hsum hr t H * U t) ∧
      ∀ t : ℝ,
        HasDerivAt U (concreteGlobalMap G ρ δ ξ hreal hconj hρ r hsum hr t H * U t) t ∧
        star (U t) * U t = 1 ∧ U t * star (U t) = 1 ∧ ‖U t - 1‖ ≤ |t| * ‖H‖ ∧
        ∀ s : Set (ConcreteExtensionCore G ρ),
          (∀ a ∈ s, concreteCoreIsometry G ρ (concreteCoreDerivation G ρ δ ξ hreal hconj a) =
            H * (a : extensionAlgebra G) - (a : extensionAlgebra G) * H) →
          Set.EqOn (concreteGlobalMap G ρ δ ξ hreal hconj hρ r hsum hr t)
            (fun b => U t * b * star (U t))
            (closure ((fun a : ConcreteExtensionCore G ρ => (a : extensionAlgebra G)) '' s)) := by
  letI := listHilbert_nontrivial G
  obtain ⟨U, hU0, hdc, hU⟩ := skewActionODE_global_unitary_exists
    (concreteGlobalMap G ρ δ ξ hreal hconj hρ r hsum hr)
    (concreteGlobalMap_zero G ρ δ ξ hreal hconj hρ r hsum hr)
    (concreteGlobalMap_add G ρ δ ξ hreal hconj hρ r hsum hr)
    (fun t => (concreteGlobalMap_isometry G ρ δ ξ hreal hconj hρ r hsum hr t).continuous)
    H ‖H‖₊ (fun t => (concreteGlobalMap_norm G ρ δ ξ hreal hconj hρ r hsum hr t H).le)
    (concreteGlobalMap_continuous G ρ δ ξ hreal hconj hρ r hsum hr H) hH
  refine ⟨U, hU0, hdc, ?_⟩
  intro t
  refine ⟨(hU t).1, (hU t).2.1, (hU t).2.2.1, (hU t).2.2.2, ?_⟩
  intro s hs
  exact concreteFlow_local_implementation_closure G ρ δ ξ hreal hconj hρ r hsum hr
    H hH U (|t| + 1) (by positivity) hU0 (fun u _ => (hU u).1) s hs t
    (by constructor <;> linarith [neg_abs_le t, le_abs_self t])

set_option maxHeartbeats 800000 in
theorem concreteFlow_coarse_global_unitary_curve_exists
    (Q : CoarseTensor A) (hQ : coarseDagger A Q = -Q) (s : Set A)
    (hs : ∀ a ∈ s, δ.toLinearMap a = coarseRight A Q a - coarseLeft A a Q) :
    ∃ U : ℝ → extensionAlgebra G, U 0 = 1 ∧
      Continuous (fun t => concreteGlobalMap G ρ δ ξ hreal hconj hρ r hsum hr t
        (concreteInnerGenerator G ρ Q) * U t) ∧
      ∀ t : ℝ,
        HasDerivAt U (concreteGlobalMap G ρ δ ξ hreal hconj hρ r hsum hr t
          (concreteInnerGenerator G ρ Q) * U t) t ∧
        star (U t) * U t = 1 ∧ U t * star (U t) = 1 ∧
        ‖U t - 1‖ ≤ |t| * ‖concreteInnerGenerator G ρ Q‖ ∧
        ‖U t - 1‖ ≤ |t| * rowColumnSize G (coarseTensorMap ρ.toLinearMap Q) ∧
        Set.EqOn (concreteGlobalMap G ρ δ ξ hreal hconj hρ r hsum hr t)
          (fun b => U t * b * star (U t))
          (closure ((fun a : A => reducedInclusion G (ρ a)) '' s)) := by
  let H := concreteInnerGenerator G ρ Q
  obtain ⟨U, hU0, hdc, hU⟩ := concreteFlow_global_unitary_curve_exists
    G ρ δ ξ hreal hconj hρ r hsum hr H (concreteInnerGenerator_skew G ρ Q hQ)
  refine ⟨U, hU0, hdc, ?_⟩
  intro t
  have hb := (hU t).2.2.2.1
  refine ⟨(hU t).1, (hU t).2.1, (hU t).2.2.1, hb,
    hb.trans (mul_le_mul_of_nonneg_left (concreteInnerGenerator_norm_le G ρ Q) (abs_nonneg t)), ?_⟩
  let c : Set (ConcreteExtensionCore G ρ) := {a |
    concreteCoreIsometry G ρ (concreteCoreDerivation G ρ δ ξ hreal hconj a) =
      H * (a : extensionAlgebra G) - (a : extensionAlgebra G) * H}
  have hi := (hU t).2.2.2.2 c (fun _ ha => ha)
  have he : Set.EqOn (concreteGlobalMap G ρ δ ξ hreal hconj hρ r hsum hr t)
      (fun b => U t * b * star (U t)) ((fun a : A => reducedInclusion G (ρ a)) '' s) := by
    rintro b ⟨a, ha, rfl⟩
    have hc : (concreteCoreEvaluation G ρ (extensionCoefficient A a) : extensionAlgebra G) =
        reducedInclusion G (ρ a) := concreteExtensionEvaluation_coefficient G ρ a
    have hd : concreteCoreEvaluation G ρ (extensionCoefficient A a) ∈ c := by
      change concreteCoreIsometry G ρ
        (concreteCoreDerivation G ρ δ ξ hreal hconj
          (concreteCoreEvaluation G ρ (extensionCoefficient A a))) = _
      rw [hc]
      exact concreteCoreDerivation_inner G ρ δ ξ hreal hconj Q a (hs a ha)
    exact hi (subset_closure ⟨_, hd, hc⟩)
  exact he.closure
    (concreteGlobalMap_isometry G ρ δ ξ hreal hconj hρ r hsum hr t).continuous
    ((continuous_const.mul continuous_id).mul continuous_const)

end CStarAbsorption
