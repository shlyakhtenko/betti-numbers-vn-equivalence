import Microstates.BoundedClosure
import Microstates.PairedGroup

namespace Microstates.BundleComparison
open CStarAbsorption CornerRepresentation CornerGroupClosure BundledCorner DensePair ThreeSteps
open scoped ComplexOrder Classical
noncomputable section
variable {A B C G : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [CStarAlgebra C] [PartialOrder C]
    [Group G] (τ : FaithfulTracialState A) (σ : FaithfulTracialState B)

omit [PartialOrder C] in
theorem dense {R : Type} [Ring R] [StarRing R] [Algebra ℂ R] (v : R →⋆ₐ[ℂ] A)
    (l : C →⋆ₐ[ℂ] A) {p : A} (r : Rep (G := G) p)
    (hl : ∀ c, ∃ x, v x = l c) (hr : ∀ g, ∃ x, v x = r.val g)
    (gen : ∀ S : StarSubalgebra ℂ A, Set.range l ⊆ S → space τ r ⊆ S →
      ∀ a ε, 0 < ε → ∃ y ∈ S, gap τ y a < ε) : DenseImage τ v := by
  have h : Submodule.span ℂ (Set.range r.val) ≤ v.range.toSubalgebra.toSubmodule := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact hr g
  intro a ε he
  obtain ⟨b,hb,hg⟩ := gen (BoundedClosure.algebra τ v.range)
    (by rintro _ ⟨c,rfl⟩; exact BoundedClosure.inc τ v.range (hl c))
    (by
      intro x hx δ hd
      obtain ⟨y,hy,gy⟩ := hx δ hd
      exact ⟨y,h hy,gy⟩) a _ (half_pos he)
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := hb _ (half_pos he)
  refine ⟨x,?_⟩
  rw [gap,← sub_add_sub_cancel (v x) b a,map_add]
  exact (norm_add_le _ _).trans_lt ((add_lt_add hx hg).trans_eq (add_halves ε))

set_option maxHeartbeats 1800000 in
theorem compare {γ : FaithfulTracialState C} {p : C} {w : ℂ} (hw : w ≠ 0)
    (ha : Function.Surjective (traceGNSInclusion τ))
    (hb : Function.Surjective (traceGNSInclusion σ))
    (h : Bundled γ p w τ G) (k : Bundled γ p w σ G) :
    ∃ θ : A ≃⋆ₐ[ℂ] B, ∀ a, σ.positiveMap (θ a) = τ.positiveMap a := by
  obtain ⟨l,r,tl,tr,hf,gen⟩ := h
  obtain ⟨m,s,tm,ts,hg,gen'⟩ := k
  let D := (l.prod m).range
  let S := PairedGroup.graph r s D
  have nz : τ.positiveMap (l p) ≠ 0 := by rw [← r.one,tr,if_pos rfl]; exact hw
  have hm : PairedLaw.Matches τ σ S := by
    refine PairedGroup.agree r s D τ σ ⟨p,rfl⟩ nz ?_ (fun g => (tr g).trans (ts g).symm)
      hf hg ?_ ?_
    · rintro _ ⟨c,rfl⟩; exact (tl c).trans (tm c).symm
    · rintro _ ⟨c,rfl⟩; exact ⟨l c,⟨c,rfl⟩,rfl⟩
    · rintro _ ⟨c,rfl⟩; exact ⟨m c,⟨c,rfl⟩,rfl⟩
  have old (c : C) : (l c,m c) ∈ S :=
    StarAlgebra.subset_adjoin ℂ _ (Or.inl (show (l c,m c) ∈ D from ⟨c,rfl⟩))
  have fresh (g : G) : (r.val g,s.val g) ∈ S :=
    StarAlgebra.subset_adjoin ℂ _ (Or.inr ⟨g,rfl⟩)
  have da := dense τ (PairedLaw.left S) l r (fun c => ⟨⟨_,old c⟩,rfl⟩)
    (fun g => ⟨⟨_,fresh g⟩,rfl⟩) gen
  have db := dense σ (PairedLaw.right S) m s (fun c => ⟨⟨_,old c⟩,rfl⟩)
    (fun g => ⟨⟨_,fresh g⟩,rfl⟩) gen'
  obtain ⟨θ,ht,_⟩ := DenseExtension.extend τ σ (PairedLaw.left S) (PairedLaw.right S)
    ha hb da db (fun x => hm _ x.property)
  exact ⟨θ,ht⟩

end
end Microstates.BundleComparison
