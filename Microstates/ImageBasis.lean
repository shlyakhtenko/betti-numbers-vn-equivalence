import Microstates.BasisShuffle

namespace Microstates.ImageBasis
open CStarAbsorption FreeBasis CornerWord ThreeSteps
open scoped ComplexOrder
noncomputable section
variable {A B C G : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [CStarAlgebra C] [Group G]
    (τ : FaithfulTracialState A) (σ : FaithfulTracialState B)
    (l : C →⋆ₐ[ℂ] A) (r : G →* unitary A) (J : A →⋆ₐ[ℂ] B)

def push : G →* unitary B where
  toFun g := ⟨J (r g).val,by
    constructor
    · rw [← map_star,← map_mul,(r g).property.1,map_one]
    · rw [← map_star,← map_mul,(r g).property.2,map_one]⟩
  map_one' := Subtype.ext (by change J (r 1).val = 1; simp)
  map_mul' g h := Subtype.ext (by
    change J (r (g*h)).val = J (r g).val * J (r h).val
    rw [map_mul r,Submonoid.coe_mul,map_mul J])

structure Relative (m : C →⋆ₐ[ℂ] B) (s : G →* unitary B) (P : StarSubalgebra ℂ B) : Prop where
  old : m.range ≤ P
  fresh : ∀ g, (s g).val ∈ P
  trace : ∀ g, g ≠ 1 → σ.positiveMap (s g).val = 0
  free : Free σ (sides m s)
  dense : ∀ S : StarSubalgebra ℂ B, Set.range m ⊆ S → (∀ g, (s g).val ∈ S) →
    (P : Set B) ⊆ MomentClosure.close σ S

theorem image (ht : ∀ x, σ.positiveMap (J x) = τ.positiveMap x) (h : Presents τ l r) :
    Relative σ (J.comp l) (push r J) J.range := by
  refine ⟨?_,fun g => ⟨(r g).val,rfl⟩,fun g hg => (ht _).trans (h.trace g hg),?_,?_⟩
  · rintro _ ⟨c,rfl⟩; exact ⟨l c,rfl⟩
  · have lift (i : Bool) (x : B) (hx : x ∈ sides (J.comp l) (push r J) i) :
        ∃ y ∈ sides l r i, J y = x := by
      cases i
      · obtain ⟨a,rfl⟩ := hx; exact ⟨l a,⟨a,rfl⟩,rfl⟩
      · obtain ⟨g,hg,rfl⟩ := hx; exact ⟨(r g).val,⟨g,hg,rfl⟩,rfl⟩
    intro i x hx
    suffices ∃ y, Alternating τ (sides l r) i y ∧ J y = x by
      obtain ⟨y,hy,rfl⟩ := this
      rw [ht]; exact h.free hy
    induction hx with
    | single j a ha z =>
      obtain ⟨y,hy,rfl⟩ := lift j a ha
      exact ⟨y,.single j y hy ((ht y).symm.trans z),rfl⟩
    | @cons j k w a ha z ne _ ih =>
      obtain ⟨y,hy,rfl⟩ := lift j a ha
      obtain ⟨b,hb,rfl⟩ := ih
      exact ⟨y*b,.cons y hy ((ht y).symm.trans z) ne hb,map_mul J y b⟩
  · rintro S hl hr _ ⟨a,rfl⟩ ε he
    obtain ⟨y,hy,gy⟩ := h.generate (S.comap J)
      (by rintro _ ⟨c,rfl⟩; exact hl ⟨c,rfl⟩) hr a ε he
    exact ⟨J y,hy,(BasisShuffle.gap_map τ σ J ht y a).trans_lt gy⟩

end
end Microstates.ImageBasis
