import CStarAbsorption.FreeCStarComparison
import CStarAbsorption.CAAPTransport

/-! Extending factor isomorphisms to actual faithfully tracial free realizations. -/
namespace CStarAbsorption
open scoped ComplexOrder

theorem starHom_comp_equiv_range {A D C : Type*}
    [Ring A] [Algebra ℂ A] [StarRing A] [Ring D] [Algebra ℂ D] [StarRing D]
    [Ring C] [Algebra ℂ C] [StarRing C] [StarModule ℂ C]
    (g : D →⋆ₐ[ℂ] C) (e : A ≃⋆ₐ[ℂ] D) :
    (g.comp (e : A →⋆ₐ[ℂ] D)).range = g.range :=
  SetLike.ext fun (c : C) => show c ∈ (g.comp (e : A →⋆ₐ[ℂ] D)).range ↔
      c ∈ g.range from ⟨fun ⟨a, ha⟩ => ⟨e a, ha⟩,
    fun ⟨d, hd⟩ => ⟨e.symm d, (congrArg g (e.apply_symm_apply d)).trans hd⟩⟩

/-- Factor isomorphisms extend to the ambient norm-generated free realizations. -/
theorem freeCStarFactorExtension_exists {ι B C : Type*}
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    {D E : ι → Type*}
    [∀ i, Ring (D i)] [∀ i, Algebra ℂ (D i)] [∀ i, StarRing (D i)]
    [∀ i, Ring (E i)] [∀ i, Algebra ℂ (E i)] [∀ i, StarRing (E i)]
    (f : ∀ i, D i →⋆ₐ[ℂ] B) (g : ∀ i, E i →⋆ₐ[ℂ] C)
    (θ : ∀ i, D i ≃⋆ₐ[ℂ] E i)
    (φ : FaithfulTracialState B) (ψ : FaithfulTracialState C)
    (hm : ∀ i d, φ.positiveMap (f i d) = ψ.positiveMap (g i (θ i d)))
    (hf : FreeFactorFamily (fun i => (f i).range.toSubalgebra) φ.positiveMap.toLinearMap)
    (hg : FreeFactorFamily (fun i => (g i).range.toSubalgebra) ψ.positiveMap.toLinearMap)
    (hgenB : Dense ((StarAlgebra.adjoin ℂ {b | ∃ i, b ∈ (f i).range}) : Set B))
    (hgenC : Dense ((StarAlgebra.adjoin ℂ {c | ∃ i, c ∈ (g i).range}) : Set C)) :
    ∃ e : B ≃⋆ₐ[ℂ] C, (∀ b, ψ.positiveMap (e b) = φ.positiveMap b) ∧
      ∀ i d, e (f i d) = g i (θ i d) :=
  freeCStarEquiv_exists f (fun i => (g i).comp (θ i : D i →⋆ₐ[ℂ] E i)) φ ψ hm hf
    (by simpa only [starHom_comp_equiv_range] using hg) hgenB
    (by simpa only [starHom_comp_equiv_range] using hgenC)

/-- Exact factor agreement determines the image of every relative subalgebra. -/
theorem factorExtension_map_subalgebra {D E B C : Type*}
    [Ring D] [Algebra ℂ D] [StarRing D] [StarModule ℂ D]
    [Ring E] [Algebra ℂ E] [StarRing E] [StarModule ℂ E]
    [CStarAlgebra B] [CStarAlgebra C]
    (f : D →⋆ₐ[ℂ] B) (g : E →⋆ₐ[ℂ] C) (θ : D ≃⋆ₐ[ℂ] E)
    (e : B ≃⋆ₐ[ℂ] C) (he : ∀ d, e (f d) = g (θ d)) (S : StarSubalgebra ℂ D) :
    (S.map f).map (e : B →⋆ₐ[ℂ] C) = (S.map (θ : D →⋆ₐ[ℂ] E)).map g :=
  (StarSubalgebra.map_map S (e : B →⋆ₐ[ℂ] C) f).trans
    ((congrArg (fun h : D →⋆ₐ[ℂ] C => S.map h) (StarAlgHom.ext he)).trans
      (StarSubalgebra.map_map S g (θ : D →⋆ₐ[ℂ] E)).symm)

/-- Surjectivity of the coefficient equivalence identifies the entire factor range. -/
theorem factorExtension_map_range {D E B C : Type*}
    [Ring D] [Algebra ℂ D] [StarRing D] [StarModule ℂ D]
    [Ring E] [Algebra ℂ E] [StarRing E] [StarModule ℂ E]
    [CStarAlgebra B] [CStarAlgebra C]
    (f : D →⋆ₐ[ℂ] B) (g : E →⋆ₐ[ℂ] C) (θ : D ≃⋆ₐ[ℂ] E)
    (e : B ≃⋆ₐ[ℂ] C) (he : ∀ d, e (f d) = g (θ d)) :
    f.range.map (e : B →⋆ₐ[ℂ] C) = g.range := by
  rw [f.range_eq_map_top, StarSubalgebra.map_map, ← StarAlgHom.range_eq_map_top,
    show (e : B →⋆ₐ[ℂ] C).comp f = g.comp (θ : D →⋆ₐ[ℂ] E) from StarAlgHom.ext he,
    starHom_comp_equiv_range]

/-- Transport CAAP on a coefficient inclusion using the extension's exact factor formula. -/
theorem factorExtension_relativeNormCAAPWithImplementation {D E B C : Type*}
    [Ring D] [Algebra ℂ D] [StarRing D] [StarModule ℂ D]
    [Ring E] [Algebra ℂ E] [StarRing E] [StarModule ℂ E]
    [CStarAlgebra B] [CStarAlgebra C]
    (f : D →⋆ₐ[ℂ] B) (g : E →⋆ₐ[ℂ] C) (θ : D ≃⋆ₐ[ℂ] E)
    (e : B ≃⋆ₐ[ℂ] C) (he : ∀ d, e (f d) = g (θ d))
    (τ : B → ℂ) (υ : C → ℂ) (ht : ∀ b, υ (e b) = τ b)
    (Q R : StarSubalgebra ℂ D)
    (h : RelativeNormCAAPWithImplementation τ f.range (Q.map f) (R.map f)) :
    RelativeNormCAAPWithImplementation υ g.range
      ((Q.map (θ : D →⋆ₐ[ℂ] E)).map g) ((R.map (θ : D →⋆ₐ[ℂ] E)).map g) := by
  simpa only [factorExtension_map_range f g θ e he,
    factorExtension_map_subalgebra f g θ e he] using
    relativeNormCAAPWithImplementation_transport e τ υ ht f.range (Q.map f) (R.map f) h

/-- Construct the ambient extension and transport the strengthened relative CAAP together. -/
theorem freeCStarFactorExtension_caap {ι B C : Type*}
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    {D E : ι → Type*}
    [∀ i, Ring (D i)] [∀ i, Algebra ℂ (D i)] [∀ i, StarRing (D i)] [∀ i, StarModule ℂ (D i)]
    [∀ i, Ring (E i)] [∀ i, Algebra ℂ (E i)] [∀ i, StarRing (E i)] [∀ i, StarModule ℂ (E i)]
    (f : ∀ i, D i →⋆ₐ[ℂ] B) (g : ∀ i, E i →⋆ₐ[ℂ] C)
    (θ : ∀ i, D i ≃⋆ₐ[ℂ] E i)
    (φ : FaithfulTracialState B) (ψ : FaithfulTracialState C)
    (hm : ∀ i d, φ.positiveMap (f i d) = ψ.positiveMap (g i (θ i d)))
    (hf : FreeFactorFamily (fun i => (f i).range.toSubalgebra) φ.positiveMap.toLinearMap)
    (hg : FreeFactorFamily (fun i => (g i).range.toSubalgebra) ψ.positiveMap.toLinearMap)
    (hgenB : Dense ((StarAlgebra.adjoin ℂ {b | ∃ i, b ∈ (f i).range}) : Set B))
    (hgenC : Dense ((StarAlgebra.adjoin ℂ {c | ∃ i, c ∈ (g i).range}) : Set C))
    (k : ι) (Q R : StarSubalgebra ℂ (D k))
    (h : RelativeNormCAAPWithImplementation φ.positiveMap (f k).range
      (Q.map (f k)) (R.map (f k))) :
    ∃ e : B ≃⋆ₐ[ℂ] C, (∀ b, ψ.positiveMap (e b) = φ.positiveMap b) ∧
      (∀ i d, e (f i d) = g i (θ i d)) ∧
      RelativeNormCAAPWithImplementation ψ.positiveMap (g k).range
        ((Q.map (θ k : D k →⋆ₐ[ℂ] E k)).map (g k))
        ((R.map (θ k : D k →⋆ₐ[ℂ] E k)).map (g k)) :=
  match freeCStarFactorExtension_exists f g θ φ ψ hm hf hg hgenB hgenC with
  | ⟨e, ht, he⟩ => ⟨e, ht, he,
      factorExtension_relativeNormCAAPWithImplementation (f k) (g k) (θ k) e (he k)
        φ.positiveMap ψ.positiveMap ht Q R h⟩

end CStarAbsorption
