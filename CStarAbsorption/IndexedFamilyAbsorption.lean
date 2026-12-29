import CStarAbsorption.FiniteFamilyStages
import Mathlib.Logic.Denumerable

/-! Absorption for arbitrary finite or countable indexing sets. -/
namespace CStarAbsorption
open Complementation
open scoped ComplexOrder CStarAlgebra
set_option maxHeartbeats 800000
variable {C : Type*} [CStarAlgebra C]

noncomputable def indexedFamilyFactorAlgebra {J : Type*}
    (B : StarSubalgebra ℂ C) (X : J → C) : Option J → StarSubalgebra ℂ C :=
  fun a => a.elim B (fun j => StarAlgebra.elemental ℂ (X j))

theorem freeFactorFamily_indexed_equiv {I J : Type*} (e : I ≃ J)
    (B : StarSubalgebra ℂ C) (X : J → C) (φ : C →ₗ[ℂ] ℂ)
    (hf : FreeFactorFamily (fun a => (indexedFamilyFactorAlgebra B X a).toSubalgebra) φ) :
    FreeFactorFamily (fun a => (indexedFamilyFactorAlgebra B (X ∘ e) a).toSubalgebra) φ :=
  (congrArg (fun F : Option I → Subalgebra ℂ C => FreeFactorFamily F φ)
    (show (fun a => (indexedFamilyFactorAlgebra B (X ∘ e) a).toSubalgebra) =
      (fun a => (indexedFamilyFactorAlgebra B X (e.optionCongr a)).toSubalgebra) from
      funext (fun a => match a with | none => rfl | some _ => rfl))).mpr
    (freeFactorFamily_reindex e.optionCongr e.optionCongr.injective
      (fun a => (indexedFamilyFactorAlgebra B X a).toSubalgebra) φ hf)

theorem indexedFamily_generation_equiv {I J : Type*} (e : I ≃ J)
    (B : StarSubalgebra ℂ C) (X : J → C) :
    (StarAlgebra.adjoin ℂ ((B : Set C) ∪ Set.range (X ∘ e))).topologicalClosure =
      (StarAlgebra.adjoin ℂ ((B : Set C) ∪ Set.range X)).topologicalClosure :=
  congrArg (fun s : Set C => (StarAlgebra.adjoin ℂ ((B : Set C) ∪ s)).topologicalClosure)
    (e.surjective.range_comp X)

variable [PartialOrder C] [StarOrderedRing C]

theorem freeGroup_finite_indexed_relative_caap {J : Type*} [Fintype J] {ι : Type} [DecidableEq ι] [Countable ι]
    (k : reducedGroupAlgebra (FreeGroup ι) →⋆ₐ[ℂ] C)
    (l : J → C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C) (ψ : FaithfulTracialState C)
    (hk : ∀ a, ψ.positiveMap (k a) = canonicalTrace (FreeGroup ι) a)
    (hl : ∀ n f, ψ.positiveMap (l n f) = semicircleIntervalComplexIntegral f)
    (hf : FreeFactorFamily (fun a =>
      (indexedFamilyFactorAlgebra k.range (fun n => l n semicircleComplexCoordinate) a).toSubalgebra)
      ψ.positiveMap.toLinearMap)
    (hgen : (StarAlgebra.adjoin ℂ ((k.range : Set C) ∪ Set.range (fun n => l n semicircleComplexCoordinate))).topologicalClosure = ⊤)
    (i j : ι) (hij : i ≠ j) :
    RelativeNormCAAPWithImplementation ψ.positiveMap k.range
      (StarAlgebra.adjoin ℂ (Set.range (fun a : {a : ι // a ≠ i} =>
        k (regularElement (FreeGroup.of a.val))))).topologicalClosure
      (StarAlgebra.elemental ℂ (k (regularElement (FreeGroup.of i)))) :=
  let e := (Fintype.equivFin J).symm
  freeGroup_finite_family_relative_caap_generated k (fun n => l (e n)) ψ hk
    (fun n => hl (e n))
    (freeFactorFamily_indexed_equiv e k.range (fun n => l n semicircleComplexCoordinate)
      ψ.positiveMap.toLinearMap hf)
    ((indexedFamily_generation_equiv e k.range (fun n => l n semicircleComplexCoordinate)).trans hgen)
    i j hij

theorem freeGroup_infinite_indexed_relative_caap {J : Type*} [Countable J] [Infinite J] {ι : Type} [DecidableEq ι] [Countable ι]
    (k : reducedGroupAlgebra (FreeGroup ι) →⋆ₐ[ℂ] C)
    (l : J → C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C) (ψ : FaithfulTracialState C)
    (hk : ∀ a, ψ.positiveMap (k a) = canonicalTrace (FreeGroup ι) a)
    (hl : ∀ n f, ψ.positiveMap (l n f) = semicircleIntervalComplexIntegral f)
    (hf : FreeFactorFamily (fun a =>
      (indexedFamilyFactorAlgebra k.range (fun n => l n semicircleComplexCoordinate) a).toSubalgebra)
      ψ.positiveMap.toLinearMap)
    (hgen : (StarAlgebra.adjoin ℂ ((k.range : Set C) ∪ Set.range (fun n => l n semicircleComplexCoordinate))).topologicalClosure = ⊤)
    (i j : ι) (hij : i ≠ j) :
    RelativeNormCAAPWithImplementation ψ.positiveMap k.range
      (StarAlgebra.adjoin ℂ (Set.range (fun a : {a : ι // a ≠ i} =>
        k (regularElement (FreeGroup.of a.val))))).topologicalClosure
      (StarAlgebra.elemental ℂ (k (regularElement (FreeGroup.of i)))) :=
  let e : ℕ ≃ J := Classical.choice inferInstance
  freeGroup_countable_relative_caap_generated k (fun n => l (e n)) ψ hk
    (fun n => hl (e n))
    (freeFactorFamily_indexed_equiv e k.range (fun n => l n semicircleComplexCoordinate)
      ψ.positiveMap.toLinearMap hf)
    ((indexedFamily_generation_equiv e k.range (fun n => l n semicircleComplexCoordinate)).trans hgen)
    i j hij

theorem freeGroup_indexed_relative_caap {J : Type*} [Countable J] {ι : Type} [DecidableEq ι] [Countable ι]
    (k : reducedGroupAlgebra (FreeGroup ι) →⋆ₐ[ℂ] C)
    (l : J → C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C) (ψ : FaithfulTracialState C)
    (hk : ∀ a, ψ.positiveMap (k a) = canonicalTrace (FreeGroup ι) a)
    (hl : ∀ n f, ψ.positiveMap (l n f) = semicircleIntervalComplexIntegral f)
    (hf : FreeFactorFamily (fun a =>
      (indexedFamilyFactorAlgebra k.range (fun n => l n semicircleComplexCoordinate) a).toSubalgebra)
      ψ.positiveMap.toLinearMap)
    (hgen : (StarAlgebra.adjoin ℂ ((k.range : Set C) ∪ Set.range (fun n => l n semicircleComplexCoordinate))).topologicalClosure = ⊤)
    (i j : ι) (hij : i ≠ j) :
    RelativeNormCAAPWithImplementation ψ.positiveMap k.range
      (StarAlgebra.adjoin ℂ (Set.range (fun a : {a : ι // a ≠ i} =>
        k (regularElement (FreeGroup.of a.val))))).topologicalClosure
      (StarAlgebra.elemental ℂ (k (regularElement (FreeGroup.of i)))) :=
  match finite_or_infinite J with
  | Or.inl hJ =>
      letI : Finite J := hJ
      letI := Fintype.ofFinite J
      freeGroup_finite_indexed_relative_caap k l ψ hk hl hf hgen i j hij
  | Or.inr hJ =>
      letI : Infinite J := hJ
      freeGroup_infinite_indexed_relative_caap k l ψ hk hl hf hgen i j hij

theorem freeGroup_indexed_trace_isomorphism {J : Type*} [Countable J] {ι : Type} [DecidableEq ι] [Countable ι]
    (k : reducedGroupAlgebra (FreeGroup ι) →⋆ₐ[ℂ] C)
    (l : J → C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C) (ψ : FaithfulTracialState C)
    (hk : ∀ a, ψ.positiveMap (k a) = canonicalTrace (FreeGroup ι) a)
    (hl : ∀ n f, ψ.positiveMap (l n f) = semicircleIntervalComplexIntegral f)
    (hf : FreeFactorFamily (fun a =>
      (indexedFamilyFactorAlgebra k.range (fun n => l n semicircleComplexCoordinate) a).toSubalgebra)
      ψ.positiveMap.toLinearMap)
    (hgen : (StarAlgebra.adjoin ℂ ((k.range : Set C) ∪ Set.range (fun n => l n semicircleComplexCoordinate))).topologicalClosure = ⊤)
    (i j : ι) (hij : i ≠ j) :
    ∃ Φ : reducedGroupAlgebra (FreeGroup ι) ≃⋆ₐ[ℂ] C,
      ∀ a, ψ.positiveMap (Φ a) = canonicalTrace (FreeGroup ι) a := by
  haveI : TopologicalSpace.SeparableSpace C := generatedFamily_separable k
    (fun n => l n semicircleComplexCoordinate) hgen
  haveI : IsClosed (k.range : Set C) :=
    reducedGroup_traceHom_closed_range k ψ.positiveMap.toLinearMap hk
  obtain ⟨θ, T, ht, hq, hr⟩ := relativeNormCAAPWithImplementation_coefficientEquiv
    ψ.positiveMap (map_continuous ψ.positiveMap) k.range
    (StarAlgebra.adjoin ℂ (Set.range (fun a : {a : ι // a ≠ i} =>
      k (regularElement (FreeGroup.of a.val))))).topologicalClosure
    (StarAlgebra.elemental ℂ (k (regularElement (FreeGroup.of i))))
    (freeGroup_indexed_relative_caap k l ψ hk hl hf hgen i j hij)
  exact ⟨(StarAlgEquiv.ofInjective k
    (reducedGroup_traceHom_injective k ψ.positiveMap.toLinearMap hk)).trans θ,
    fun a => (ht (k.rangeRestrict a)).trans (hk a)⟩

end CStarAbsorption
