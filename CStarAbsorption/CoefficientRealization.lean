import CStarAbsorption.ConsecutiveStageCAAP
import Mathlib.Analysis.CStarAlgebra.Hom

/-! Closedness of trace-preserving reduced-group coefficient realizations. -/
namespace CStarAbsorption
open Complementation
open scoped ComplexOrder
variable {C : Type*} [CStarAlgebra C]

theorem reducedGroup_traceHom_injective {G : Type*} [Group G]
    (k : reducedGroupAlgebra G →⋆ₐ[ℂ] C) (τ : C →ₗ[ℂ] ℂ)
    (hk : ∀ a, τ (k a) = canonicalTrace G a) : Function.Injective k := by
  intro a b hab
  apply sub_eq_zero.mp
  apply (canonicalTrace_faithful (a - b)).mp
  simp only [← hk, map_mul, map_star, map_sub, hab, sub_self, star_zero, mul_zero, map_zero]

theorem reducedGroup_traceHom_isometry {G : Type*} [Group G]
    (k : reducedGroupAlgebra G →⋆ₐ[ℂ] C) (τ : C →ₗ[ℂ] ℂ)
    (hk : ∀ a, τ (k a) = canonicalTrace G a) : Isometry k :=
  NonUnitalStarAlgHom.isometry k (reducedGroup_traceHom_injective k τ hk)

theorem reducedGroup_traceHom_closed_range {G : Type*} [Group G]
    (k : reducedGroupAlgebra G →⋆ₐ[ℂ] C) (τ : C →ₗ[ℂ] ℂ)
    (hk : ∀ a, τ (k a) = canonicalTrace G a) : IsClosed (k.range : Set C) :=
  (reducedGroup_traceHom_isometry k τ hk).isClosedEmbedding.isClosed_range

variable [PartialOrder C] [StarOrderedRing C] [TopologicalSpace.SeparableSpace C]

theorem freeGroup_finite_stage_caap_from_trace {ι : Type} [DecidableEq ι]
    (k : reducedGroupAlgebra (FreeGroup ι) →⋆ₐ[ℂ] C)
    (l : ℕ → C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C) (ψ : FaithfulTracialState C)
    (hk : ∀ a, ψ.positiveMap (k a) = canonicalTrace (FreeGroup ι) a)
    (hl : ∀ n f, ψ.positiveMap (l n f) = semicircleIntervalComplexIntegral f)
    (hf : FreeFactorFamily (fun a =>
      (sequenceFactorAlgebra k.range (fun n => l n semicircleComplexCoordinate) a).toSubalgebra)
      ψ.positiveMap.toLinearMap)
    (i j : ι) (hij : i ≠ j) (n : ℕ) :
    let D := finiteExtensionAlgebra k.range (fun n => l n semicircleComplexCoordinate) n
    RelativeNormCAAPWithImplementation (fun a : D => ψ.positiveMap a.val)
      (k.range.comap D.subtype)
      (((StarAlgebra.adjoin ℂ (Set.range (fun a : {a : ι // a ≠ i} =>
        k (regularElement (FreeGroup.of a.val))))).topologicalClosure).comap D.subtype)
      ((StarAlgebra.elemental ℂ (k (regularElement (FreeGroup.of i)))).comap D.subtype) :=
  letI := reducedGroup_traceHom_closed_range k ψ.positiveMap.toLinearMap hk
  freeGroup_finite_stage_caap k l ψ hk hl hf i j hij n

theorem freeGroup_consecutive_stage_caap_from_trace {ι : Type} [DecidableEq ι]
    (k : reducedGroupAlgebra (FreeGroup ι) →⋆ₐ[ℂ] C)
    (l : ℕ → C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C) (ψ : FaithfulTracialState C)
    (hk : ∀ a, ψ.positiveMap (k a) = canonicalTrace (FreeGroup ι) a)
    (hl : ∀ n f, ψ.positiveMap (l n f) = semicircleIntervalComplexIntegral f)
    (hf : FreeFactorFamily (fun a =>
      (sequenceFactorAlgebra k.range (fun n => l n semicircleComplexCoordinate) a).toSubalgebra)
      ψ.positiveMap.toLinearMap)
    (i j : ι) (hij : i ≠ j) (n : ℕ) :
    let D := finiteExtensionAlgebra k.range (fun n => l n semicircleComplexCoordinate) (n + 1)
    RelativeNormCAAPWithImplementation (fun a : D => ψ.positiveMap a.val)
      ((finiteExtensionAlgebra k.range (fun n => l n semicircleComplexCoordinate) n).comap D.subtype)
      (((StarAlgebra.adjoin ℂ (Set.range (fun a : {a : ι // a ≠ i} =>
        k (regularElement (FreeGroup.of a.val))))).topologicalClosure).comap D.subtype)
      ((StarAlgebra.elemental ℂ (k (regularElement (FreeGroup.of i)))).comap D.subtype) :=
  letI := reducedGroup_traceHom_closed_range k ψ.positiveMap.toLinearMap hk
  freeGroup_consecutive_stage_caap k l ψ hk hl hf i j hij n

theorem freeGroup_countable_relative_caap_from_trace {ι : Type} [DecidableEq ι]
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
  letI := reducedGroup_traceHom_closed_range k ψ.positiveMap.toLinearMap hk
  freeGroup_countable_relative_caap k l ψ hk hl hf hgen i j hij

end CStarAbsorption
