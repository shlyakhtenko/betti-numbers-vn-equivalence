import CStarAbsorption.CoefficientRealization
import CStarAbsorption.ModelSeparability

/-! Separability follows from the generated countable realization. -/
namespace CStarAbsorption
open TopologicalSpace Complementation
open scoped ComplexOrder CStarAlgebra
variable {C : Type*} [CStarAlgebra C]

theorem separable_star_adjoin_closure {s : Set C} (hs : IsSeparable s) :
    IsSeparable ((StarAlgebra.adjoin ℂ s).topologicalClosure : Set C) :=
  match hs with
  | ⟨c, hc, hsc⟩ => (countable_star_adjoin_closure_separable hc).mono
      (StarSubalgebra.topologicalClosure_minimal
        (StarAlgebra.adjoin_le (hsc.trans
          (closure_minimal (fun _ ha => subset_closure (StarAlgebra.subset_adjoin ℂ c ha))
            isClosed_closure))) isClosed_closure)

theorem countableExtensionAlgebra_separable {A : Type*} [CStarAlgebra A]
    [SeparableSpace A] (k : A →⋆ₐ[ℂ] C) (X : ℕ → C) :
    IsSeparable (countableExtensionAlgebra k.range X : Set C) :=
  separable_star_adjoin_closure
    ((isSeparable_range (f := k) (map_continuous k)).union (Set.countable_range X).isSeparable)

theorem countableExtension_generated_separable {A : Type*} [CStarAlgebra A]
    [SeparableSpace A] (k : A →⋆ₐ[ℂ] C) (X : ℕ → C)
    (hgen : countableExtensionAlgebra k.range X = ⊤) : SeparableSpace C :=
  isSeparable_univ_iff.mp ((congrArg
    (fun S : StarSubalgebra ℂ C => IsSeparable (S : Set C)) hgen).mp
      (countableExtensionAlgebra_separable k X))

variable [PartialOrder C] [StarOrderedRing C]

theorem freeGroup_countable_relative_caap_generated {ι : Type} [DecidableEq ι] [Countable ι]
    (k : reducedGroupAlgebra (FreeGroup ι) →⋆ₐ[ℂ] C)
    (l : ℕ → C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C) (ψ : FaithfulTracialState C)
    (hk : ∀ a, ψ.positiveMap (k a) = canonicalTrace (FreeGroup ι) a)
    (hl : ∀ n f, ψ.positiveMap (l n f) = semicircleIntervalComplexIntegral f)
    (hf : FreeFactorFamily (fun a =>
      (sequenceFactorAlgebra k.range (fun n => l n semicircleComplexCoordinate) a).toSubalgebra)
      ψ.positiveMap.toLinearMap)
    (hgen : countableExtensionAlgebra k.range (fun n => l n semicircleComplexCoordinate) = ⊤)
    (i j : ι) (hij : i ≠ j) :
    RelativeNormCAAPWithImplementation ψ.positiveMap k.range
      (StarAlgebra.adjoin ℂ (Set.range (fun a : {a : ι // a ≠ i} =>
        k (regularElement (FreeGroup.of a.val))))).topologicalClosure
      (StarAlgebra.elemental ℂ (k (regularElement (FreeGroup.of i)))) :=
  letI := countableExtension_generated_separable k (fun n => l n semicircleComplexCoordinate) hgen
  freeGroup_countable_relative_caap_from_trace k l ψ hk hl hf hgen i j hij

set_option maxHeartbeats 800000 in
theorem freeGroup_countable_trace_isomorphism {ι : Type} [DecidableEq ι] [Countable ι]
    (k : reducedGroupAlgebra (FreeGroup ι) →⋆ₐ[ℂ] C)
    (l : ℕ → C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C) (ψ : FaithfulTracialState C)
    (hk : ∀ a, ψ.positiveMap (k a) = canonicalTrace (FreeGroup ι) a)
    (hl : ∀ n f, ψ.positiveMap (l n f) = semicircleIntervalComplexIntegral f)
    (hf : FreeFactorFamily (fun a =>
      (sequenceFactorAlgebra k.range (fun n => l n semicircleComplexCoordinate) a).toSubalgebra)
      ψ.positiveMap.toLinearMap)
    (hgen : countableExtensionAlgebra k.range (fun n => l n semicircleComplexCoordinate) = ⊤)
    (i j : ι) (hij : i ≠ j) :
    ∃ Φ : reducedGroupAlgebra (FreeGroup ι) ≃⋆ₐ[ℂ] C,
      ∀ a, ψ.positiveMap (Φ a) = canonicalTrace (FreeGroup ι) a := by
  haveI : SeparableSpace C := countableExtension_generated_separable k
    (fun n => l n semicircleComplexCoordinate) hgen
  haveI : IsClosed (k.range : Set C) :=
    reducedGroup_traceHom_closed_range k ψ.positiveMap.toLinearMap hk
  obtain ⟨θ, T, ht, hq, hr⟩ := relativeNormCAAPWithImplementation_coefficientEquiv
    ψ.positiveMap (map_continuous ψ.positiveMap) k.range
    (StarAlgebra.adjoin ℂ (Set.range (fun a : {a : ι // a ≠ i} =>
      k (regularElement (FreeGroup.of a.val))))).topologicalClosure
    (StarAlgebra.elemental ℂ (k (regularElement (FreeGroup.of i))))
    (freeGroup_countable_relative_caap_generated k l ψ hk hl hf hgen i j hij)
  exact ⟨(StarAlgEquiv.ofInjective k
    (reducedGroup_traceHom_injective k ψ.positiveMap.toLinearMap hk)).trans θ,
    fun a => (ht (k.rangeRestrict a)).trans (hk a)⟩

end CStarAbsorption
