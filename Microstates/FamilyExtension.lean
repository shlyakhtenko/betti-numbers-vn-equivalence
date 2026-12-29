import Microstates.DenseExtension
import Microstates.FamilyLaw

/-! Uniqueness of a finite family of free attachments over a common old algebra.
The two ambient algebras need only have faithful normal tracial realizations. -/
namespace Microstates.FamilyExtension
open CStarAbsorption ThreeSteps DensePair PairedLaw FamilyLaw SummandFree CornerWord
open scoped ComplexOrder
noncomputable section
variable {A B C M I : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [CStarAlgebra C] [CStarAlgebra M] [Fintype I]
    (τ : FaithfulTracialState A) (σ : FaithfulTracialState B)
    (l : C →⋆ₐ[ℂ] A) (r : C →⋆ₐ[ℂ] B)
    (f : I → M →ₗ[ℂ] A) (g : I → M →ₗ[ℂ] B)

structure Model : Prop where
  onto : Function.Surjective (traceGNSInclusion τ)
  mult : ∀ i x y, f i (x*y) = f i x * f i y
  adj : ∀ i x, f i (star x) = star (f i x)
  weight : ∀ i, τ.positiveMap (f i 1) ≠ 0
  generate : ∀ S : StarSubalgebra ℂ A, Set.range l ⊆ S →
    (∀ i, Set.range (f i) ⊆ S) → ∀ a ε, 0 < ε → ∃ y ∈ S, gap τ y a < ε
  free : ∀ i, Free τ (compressed l.range f i)

omit [Fintype I] in
theorem denseOfModel (h : Model τ l f) {R : Type} [Ring R] [StarRing R] [Algebra ℂ R]
    (v : R →⋆ₐ[ℂ] A) (hl : ∀ c, ∃ x, v x = l c) (hf : ∀ i a, ∃ x, v x = f i a) :
    DenseImage τ v := by
  intro a ε he
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := h.generate v.range (by rintro _ ⟨c,rfl⟩; exact hl c)
    (by rintro i _ ⟨b,rfl⟩; exact hf i b) a ε he
  exact ⟨x,hx⟩

set_option maxHeartbeats 1600000 in
theorem unique (h : Model τ l f) (k : Model σ r g)
    (hold : ∀ c, τ.positiveMap (l c) = σ.positiveMap (r c))
    (hnew : ∀ i x, τ.positiveMap (f i x) = σ.positiveMap (g i x))
    (hp : ∀ i, ∃ c, l c = f i 1 ∧ r c = g i 1) :
    ∃ θ : A ≃⋆ₐ[ℂ] B, (∀ a, σ.positiveMap (θ a) = τ.positiveMap a) ∧
      (∀ c, θ (l c) = r c) ∧ ∀ i x, θ (f i x) = g i x := by
  let D := (l.prod r).range
  let S := paired f g D Finset.univ
  have hm : Matches τ σ S := by
    refine agree f g D τ σ l.range r.range ?_ ?_ h.mult k.mult h.adj k.adj ?_
      h.weight ?_ hnew h.free k.free _
    · rintro _ ⟨c,rfl⟩; exact ⟨c,rfl⟩
    · rintro _ ⟨c,rfl⟩; exact ⟨c,rfl⟩
    · intro i
      obtain ⟨c,a,b⟩ := hp i
      exact ⟨c,Prod.ext a b⟩
    · rintro _ ⟨c,rfl⟩; exact hold c
  have old (c : C) : (l c,r c) ∈ S :=
    StarAlgebra.subset_adjoin ℂ _ (Or.inl (show (l c,r c) ∈ D from ⟨c,rfl⟩))
  have fresh (i : I) (x : M) : (f i x,g i x) ∈ S :=
    StarAlgebra.subset_adjoin ℂ _ (Or.inr ⟨i,Finset.mem_univ i,x,rfl⟩)
  have da := denseOfModel τ l f h (left S) (fun c => ⟨⟨_,old c⟩,rfl⟩)
    (fun i x => ⟨⟨_,fresh i x⟩,rfl⟩)
  have db := denseOfModel σ r g k (right S) (fun c => ⟨⟨_,old c⟩,rfl⟩)
    (fun i x => ⟨⟨_,fresh i x⟩,rfl⟩)
  obtain ⟨θ,ht,he⟩ := DenseExtension.extend τ σ (left S) (right S)
    h.onto k.onto da db (fun x => hm _ x.property)
  exact ⟨θ,ht,fun c => he ⟨_,old c⟩,fun i x => he ⟨_,fresh i x⟩⟩

end
end Microstates.FamilyExtension
