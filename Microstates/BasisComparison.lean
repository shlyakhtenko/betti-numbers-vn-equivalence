import Microstates.FreeBasis

namespace Microstates.BasisComparison
open CStarAbsorption FreeBasis DensePair PairedLaw
open scoped ComplexOrder Classical
noncomputable section
variable {A B C G : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [CStarAlgebra C] [Group G]
    (τ : FaithfulTracialState A) (σ : FaithfulTracialState B)
    (l : C →⋆ₐ[ℂ] A) (m : C →⋆ₐ[ℂ] B) (r : G →* unitary A) (s : G →* unitary B)

theorem dense {R : Type} [Ring R] [StarRing R] [Algebra ℂ R] (h : Presents τ l r)
    (v : R →⋆ₐ[ℂ] A) (hl : ∀ c, ∃ x, v x = l c) (hr : ∀ g, ∃ x, v x = (r g).val) :
    DenseImage τ v := by
  intro a ε he
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := h.generate v.range (by rintro _ ⟨c,rfl⟩; exact hl c) hr a ε he
  exact ⟨x,hx⟩

set_option maxHeartbeats 1600000 in
theorem compare (ha : Function.Surjective (traceGNSInclusion τ))
    (hb : Function.Surjective (traceGNSInclusion σ))
    (ht : ∀ x, τ.positiveMap (l x) = σ.positiveMap (m x))
    (h : Presents τ l r) (k : Presents σ m s) :
    ∃ θ : A ≃⋆ₐ[ℂ] B, (∀ a, σ.positiveMap (θ a) = τ.positiveMap a) ∧
      (∀ c, θ (l c) = m c) ∧ ∀ g, θ (r g).val = (s g).val := by
  let D := (l.prod m).range
  let S := PairedGroup.graph (rep r) (rep s) D
  have hn : τ.positiveMap 1 ≠ 0 := by rw [τ.normalized]; exact one_ne_zero
  have hm : Matches τ σ S := by
    refine PairedGroup.agree (rep r) (rep s) D τ σ D.one_mem hn ?_ ?_
      (closed τ l r h) (closed σ m s k) ?_ ?_
    · rintro _ ⟨c,rfl⟩; exact ht c
    · intro g
      by_cases hg : g = 1
      · rw [hg,(rep r).one,(rep s).one,τ.normalized,σ.normalized]
      exact (h.trace g hg).trans (k.trace g hg).symm
    · rintro _ ⟨c,rfl⟩; exact ⟨c,by simp⟩
    · rintro _ ⟨c,rfl⟩; exact ⟨c,by simp⟩
  have old (c : C) : (l c,m c) ∈ S :=
    StarAlgebra.subset_adjoin ℂ _ (Or.inl (show (l c,m c) ∈ D from ⟨c,rfl⟩))
  have fresh (g : G) : ((r g).val,(s g).val) ∈ S :=
    StarAlgebra.subset_adjoin ℂ _ (Or.inr ⟨g,rfl⟩)
  have da := dense τ l r h (left S) (fun c => ⟨⟨_,old c⟩,rfl⟩) (fun g => ⟨⟨_,fresh g⟩,rfl⟩)
  have db := dense σ m s k (right S) (fun c => ⟨⟨_,old c⟩,rfl⟩) (fun g => ⟨⟨_,fresh g⟩,rfl⟩)
  obtain ⟨θ,te,he⟩ := DenseExtension.extend τ σ (left S) (right S) ha hb da db
    (fun x => hm _ x.property)
  exact ⟨θ,te,fun c => he ⟨_,old c⟩,fun g => he ⟨_,fresh g⟩⟩

end
end Microstates.BasisComparison
