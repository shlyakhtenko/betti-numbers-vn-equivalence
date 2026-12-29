import CStarAbsorption.FreeCStarFactorExtension
import CStarAbsorption.TracialFreeProductComparison
import CStarAbsorption.FactorImplementationImages

/-! Extension by the identity on a semicircular factor. -/
namespace CStarAbsorption
open scoped ComplexOrder

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

theorem semicircularFactorFamily_dense (i : A →⋆ₐ[ℂ] B)
    (j : C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] B)
    (hgen : (StarAlgebra.adjoin ℂ (Set.range i ∪ {j semicircleComplexCoordinate})).topologicalClosure
      = ⊤) :
    Dense ((StarAlgebra.adjoin ℂ
      {b | ∃ k, b ∈ (tracialSourceFactorMap i j k).range}) : Set B) :=
  (show Dense ((StarAlgebra.adjoin ℂ (Set.range i ∪ {j semicircleComplexCoordinate})) : Set B)
    from dense_iff_closure_eq.mpr (congrArg (fun S : StarSubalgebra ℂ B => (S : Set B)) hgen)).mono
      (StarAlgebra.adjoin_mono (fun _ hb => hb.elim
        (fun ⟨a, ha⟩ => ⟨true, (a, 0), ha⟩)
        (fun hb => ⟨false, (0, semicircleComplexCoordinate), hb.symm⟩)))

/-- The coefficient equivalence extends by the identity on the full semicircular calculus. -/
theorem semicircularFactorExtension_exists {D C : Type*}
    [CStarAlgebra D] [CStarAlgebra C]
    [PartialOrder B] [StarOrderedRing B] [PartialOrder C] [StarOrderedRing C]
    (i : A →⋆ₐ[ℂ] B) (j : C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] B)
    (k : D →⋆ₐ[ℂ] C) (l : C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C)
    (θ : A ≃⋆ₐ[ℂ] D) (φ : FaithfulTracialState B) (ψ : FaithfulTracialState C)
    (hi : ∀ a, φ.positiveMap (i a) = ψ.positiveMap (k (θ a)))
    (hj : ∀ s, φ.positiveMap (j s) = semicircleIntervalComplexIntegral s)
    (hl : ∀ s, ψ.positiveMap (l s) = semicircleIntervalComplexIntegral s)
    (hf : FreeFactorFamily (fun b : Bool => if b then i.range.toSubalgebra
      else j.range.toSubalgebra) φ.positiveMap.toLinearMap)
    (hg : FreeFactorFamily (fun b : Bool => if b then k.range.toSubalgebra
      else l.range.toSubalgebra) ψ.positiveMap.toLinearMap)
    (hgenB : (StarAlgebra.adjoin ℂ (Set.range i ∪ {j semicircleComplexCoordinate})).topologicalClosure
      = ⊤)
    (hgenC : (StarAlgebra.adjoin ℂ (Set.range k ∪ {l semicircleComplexCoordinate})).topologicalClosure
      = ⊤) :
    ∃ e : B ≃⋆ₐ[ℂ] C, (∀ b, ψ.positiveMap (e b) = φ.positiveMap b) ∧
      (∀ a, e (i a) = k (θ a)) ∧ ∀ s, e (j s) = l s :=
  match freeCStarEquiv_exists (tracialSourceFactorMap i j)
      (tracialSourceFactorMap (k.comp (θ : A →⋆ₐ[ℂ] D)) l) φ ψ
      (fun b => Bool.rec (fun p => (hj p.2).trans (hl p.2).symm) (fun p => hi p.1) b)
      (by simpa only [tracialSourceFactorMap_range] using hf)
      (by simpa only [tracialSourceFactorMap_range, starHom_comp_equiv_range] using hg)
      (semicircularFactorFamily_dense i j hgenB)
      (semicircularFactorFamily_dense (k.comp (θ : A →⋆ₐ[ℂ] D)) l
        (by simpa only [show Set.range (k.comp (θ : A →⋆ₐ[ℂ] D)) = Set.range k from
          congrArg (fun S : StarSubalgebra ℂ C => (S : Set C)) (starHom_comp_equiv_range k θ)]
          using hgenC)) with
  | ⟨e, ht, he⟩ => ⟨e, ht, fun a => he true (a, 0), fun s => he false (0, s)⟩

/-- The semicircular extension transports CAAP and restores the original implementation algebra. -/
theorem semicircularFactorExtension_caap {D C : Type*}
    [CStarAlgebra D] [CStarAlgebra C]
    [PartialOrder B] [StarOrderedRing B] [PartialOrder C] [StarOrderedRing C]
    (i : A →⋆ₐ[ℂ] B) (j : C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] B)
    (k : D →⋆ₐ[ℂ] C) (l : C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C)
    (θ : A ≃⋆ₐ[ℂ] D) (φ : FaithfulTracialState B) (ψ : FaithfulTracialState C)
    (hi : ∀ a, φ.positiveMap (i a) = ψ.positiveMap (k (θ a)))
    (hj : ∀ s, φ.positiveMap (j s) = semicircleIntervalComplexIntegral s)
    (hl : ∀ s, ψ.positiveMap (l s) = semicircleIntervalComplexIntegral s)
    (hf : FreeFactorFamily (fun b : Bool => if b then i.range.toSubalgebra
      else j.range.toSubalgebra) φ.positiveMap.toLinearMap)
    (hg : FreeFactorFamily (fun b : Bool => if b then k.range.toSubalgebra
      else l.range.toSubalgebra) ψ.positiveMap.toLinearMap)
    (hgenB : (StarAlgebra.adjoin ℂ (Set.range i ∪ {j semicircleComplexCoordinate})).topologicalClosure
      = ⊤)
    (hgenC : (StarAlgebra.adjoin ℂ (Set.range k ∪ {l semicircleComplexCoordinate})).topologicalClosure
      = ⊤)
    (m : A →⋆ₐ[ℂ] D) (Q R : StarSubalgebra ℂ A) (T : unitary D)
    (hQ : ∀ a ∈ Q, θ a = m a)
    (hR : ∀ a ∈ R, θ a = (T : D) * m a * star (T : D))
    (h : RelativeNormCAAPWithImplementation φ.positiveMap i.range (Q.map i) (R.map i)) :
    ∃ e : B ≃⋆ₐ[ℂ] C, (∀ b, ψ.positiveMap (e b) = φ.positiveMap b) ∧
      (∀ a, e (i a) = k (θ a)) ∧ (∀ s, e (j s) = l s) ∧
      RelativeNormCAAPWithImplementation ψ.positiveMap k.range
        ((Q.map m).map k) ((R.map m).map k) :=
  match semicircularFactorExtension_exists i j k l θ φ ψ hi hj hl hf hg hgenB hgenC with
  | ⟨e, ht, he, hs⟩ => ⟨e, ht, he, hs,
      factorExtension_caap_restore i k θ e he φ.positiveMap ψ.positiveMap ht m Q R T hQ hR h⟩

end CStarAbsorption
