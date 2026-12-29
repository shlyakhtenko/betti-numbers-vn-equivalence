import CStarAbsorption.TracialSourceDivergence
import CStarAbsorption.DivergenceDescent

/-! # The descended derivation on the concrete algebraic range -/
namespace CStarAbsorption

variable {A C : Type} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
  [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
open scoped ComplexOrder

abbrev TracialSourceCore (i : A →⋆ₐ[ℂ] C)
    (j : C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C) : Type :=
  (tracialSourceEvaluation i j).range

noncomputable def tracialSourceCoreEvaluation (i : A →⋆ₐ[ℂ] C)
    (j : C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C) :
    AlgebraicExtension A →⋆ₐ[ℂ] TracialSourceCore i j :=
  (tracialSourceEvaluation i j).rangeRestrict

theorem tracialSourceCoreEvaluation_surjective (i : A →⋆ₐ[ℂ] C)
    (j : C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C) :
    Function.Surjective (tracialSourceCoreEvaluation i j) := by
  intro x
  obtain ⟨a, ha⟩ := x.property
  exact ⟨a, Subtype.ext ha⟩

noncomputable def tracialSourceCoreTrace (τ : FaithfulTracialState C)
    (i : A →⋆ₐ[ℂ] C) (j : C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C) :
    TracialSourceCore i j →ₗ[ℂ] ℂ :=
  τ.positiveMap.toLinearMap.comp (tracialSourceEvaluation i j).range.subtype.toLinearMap

theorem tracialSourceCoreTrace_faithful (τ : FaithfulTracialState C)
    (i : A →⋆ₐ[ℂ] C) (j : C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C)
    (x : TracialSourceCore i j) (hx : tracialSourceCoreTrace τ i j (star x * x) = 0) : x = 0 := by
  apply Subtype.ext
  exact τ.faithful (x : C) hx

variable (τ : FaithfulTracialState C) (i : A →⋆ₐ[ℂ] C)
  (j : C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C)
  (hf : FreeFactorFamily
    (fun b : Bool => if b then j.range.toSubalgebra else i.range.toSubalgebra)
    τ.positiveMap.toLinearMap)
  (hj : ∀ a, τ.positiveMap (j a) = semicircleIntervalComplexIntegral a)
  (δ : CoarseDerivation A) (ξ : A)
  (hreal : coarseDerivationIsReal A δ)
  (hconj : IsCoarseConjugateVariable A (τ.positiveMap.toLinearMap.comp i.toLinearMap) δ ξ)
include hf hj hreal hconj

theorem tracialSourceCore_kernel_invariant (a : AlgebraicExtension A)
    (ha : tracialSourceCoreEvaluation i j a = 0) :
    tracialSourceCoreEvaluation i j (extensionDerivation A δ ξ a) = 0 :=
  divergence_kernel_invariant (tracialSourceCoreEvaluation i j) (tracialSourceCoreTrace τ i j)
    (tracialSourceCoreTrace_faithful τ i j) (extensionDerivation A δ ξ)
    (extensionDerivation_leibniz A δ ξ) (extensionDerivation_star A δ ξ hreal hconj.1)
    (tracialSource_zero_divergence τ i j hf hj δ ξ hconj) a ha

noncomputable def tracialSourceCoreDerivation :
    TracialSourceCore i j →ₗ[ℂ] TracialSourceCore i j :=
  representedDescent (tracialSourceCoreEvaluation i j) (tracialSourceCoreEvaluation_surjective i j)
    (extensionDerivation A δ ξ) (tracialSourceCore_kernel_invariant τ i j hf hj δ ξ hreal hconj)

theorem tracialSourceCoreDerivation_apply (a : AlgebraicExtension A) :
    tracialSourceCoreDerivation τ i j hf hj δ ξ hreal hconj (tracialSourceCoreEvaluation i j a) =
      tracialSourceCoreEvaluation i j (extensionDerivation A δ ξ a) :=
  representedDescent_apply (tracialSourceCoreEvaluation i j) (tracialSourceCoreEvaluation_surjective i j)
    (extensionDerivation A δ ξ) (tracialSourceCore_kernel_invariant τ i j hf hj δ ξ hreal hconj) a

theorem tracialSourceCoreDerivation_leibniz (x y : TracialSourceCore i j) :
    tracialSourceCoreDerivation τ i j hf hj δ ξ hreal hconj (x * y) =
      x * tracialSourceCoreDerivation τ i j hf hj δ ξ hreal hconj y +
        tracialSourceCoreDerivation τ i j hf hj δ ξ hreal hconj x * y :=
  representedDescent_leibniz (tracialSourceCoreEvaluation i j) (tracialSourceCoreEvaluation_surjective i j)
    (extensionDerivation A δ ξ) (tracialSourceCore_kernel_invariant τ i j hf hj δ ξ hreal hconj)
    (extensionDerivation_leibniz A δ ξ) x y

theorem tracialSourceCoreDerivation_star (x : TracialSourceCore i j) :
    tracialSourceCoreDerivation τ i j hf hj δ ξ hreal hconj (star x) =
      star (tracialSourceCoreDerivation τ i j hf hj δ ξ hreal hconj x) :=
  representedDescent_star (tracialSourceCoreEvaluation i j) (tracialSourceCoreEvaluation_surjective i j)
    (extensionDerivation A δ ξ) (tracialSourceCore_kernel_invariant τ i j hf hj δ ξ hreal hconj)
    (extensionDerivation_star A δ ξ hreal hconj.1) x

theorem tracialSourceCoreDerivation_divergence (x : TracialSourceCore i j) :
    tracialSourceCoreTrace τ i j (tracialSourceCoreDerivation τ i j hf hj δ ξ hreal hconj x) = 0 :=
  representedDescent_divergence (tracialSourceCoreEvaluation i j) (tracialSourceCoreEvaluation_surjective i j)
    (extensionDerivation A δ ξ) (tracialSourceCore_kernel_invariant τ i j hf hj δ ξ hreal hconj)
    (tracialSourceCoreTrace τ i j) (tracialSource_zero_divergence τ i j hf hj δ ξ hconj) x

theorem tracialSourceCoreDerivation_unique (E : TracialSourceCore i j →ₗ[ℂ] TracialSourceCore i j)
    (hE : ∀ a, E (tracialSourceCoreEvaluation i j a) =
      tracialSourceCoreEvaluation i j (extensionDerivation A δ ξ a)) :
    E = tracialSourceCoreDerivation τ i j hf hj δ ξ hreal hconj :=
  representedDescent_unique (tracialSourceCoreEvaluation i j) (tracialSourceCoreEvaluation_surjective i j)
    (extensionDerivation A δ ξ) (tracialSourceCore_kernel_invariant τ i j hf hj δ ξ hreal hconj) E hE

theorem tracialSourceCoreDerivation_coefficient (a : A) :
    (tracialSourceCoreDerivation τ i j hf hj δ ξ hreal hconj
      (tracialSourceCoreEvaluation i j (extensionCoefficient A a)) : C) =
      coarseSandwich i (j semicircleComplexCoordinate) (δ.toLinearMap a) := by
  rw [tracialSourceCoreDerivation_apply]
  exact extensionEvaluation_derivation_coefficient i
    (j semicircleComplexCoordinate) (tracialSourceSemicircular_star j) δ ξ a

theorem tracialSourceCoreDerivation_variable :
    (tracialSourceCoreDerivation τ i j hf hj δ ξ hreal hconj
      (tracialSourceCoreEvaluation i j (extensionVariable A)) : C) =
      -i ξ := by
  rw [tracialSourceCoreDerivation_apply]
  exact extensionEvaluation_derivation_variable i
    (j semicircleComplexCoordinate) (tracialSourceSemicircular_star j) δ ξ

end CStarAbsorption
