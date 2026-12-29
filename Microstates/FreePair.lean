import Microstates.ScalarSeparation

namespace Microstates.FreePair
open CStarAbsorption CornerWord SummandFree
open scoped ComplexOrder
noncomputable section
variable {A B C D E : Type} [CStarAlgebra A] [PartialOrder A]
  [CStarAlgebra B] [PartialOrder B] [CStarAlgebra C] [CStarAlgebra D] [CStarAlgebra E]
  (τ : FaithfulTracialState A) (σ : FaithfulTracialState B)
  (l : C →⋆ₐ[ℂ] A) (r : D →⋆ₐ[ℂ] A)

def sides (i : Bool) := if i then Set.range r else Set.range l

def Independent : Prop := Free τ (sides l r)

theorem restrict (h : Independent τ l r) (k : E →⋆ₐ[ℂ] C) :
    Independent τ (l.comp k) r := by
  have sub (i : Bool) : sides (l.comp k) r i ⊆ sides l r i := by
    cases i
    · rintro _ ⟨x,rfl⟩; exact ⟨k x,rfl⟩
    · exact Set.Subset.rfl
  intro i x hx
  apply h (i := i) (w := x)
  induction hx with
  | single j a ha z => exact .single j a (sub j ha) z
  | cons a ha z ne _ ih => exact .cons a (sub _ ha) z ne ih

theorem fromCompressed (h : Free τ (compressed l.range (fun _ : Unit => r.toLinearMap) ())) :
    Independent τ l r := by
  have sub (i : Bool) : sides l r i ⊆ compressed l.range (fun _ : Unit => r.toLinearMap) () i := by
    cases i
    · rintro _ ⟨a,rfl⟩
      refine ⟨l a,StarAlgebra.subset_adjoin ℂ _ (Or.inl ⟨a,rfl⟩),?_⟩
      change r 1 * l a * r 1 = l a
      rw [map_one,one_mul,mul_one]
    · exact Set.Subset.rfl
  intro i x hx
  apply h (i := i) (w := x)
  induction hx with
  | single j a ha z => exact .single j a (sub j ha) z
  | cons a ha z ne _ ih => exact .cons a (sub _ ha) z ne ih

theorem transport (h : Independent τ l r) (f : A →⋆ₐ[ℂ] B)
    (ht : ∀ x, σ.positiveMap (f x) = τ.positiveMap x) :
    Independent σ (f.comp l) (f.comp r) := by
  have lift (i : Bool) (x : B) (hx : x ∈ sides (f.comp l) (f.comp r) i) :
      ∃ y ∈ sides l r i, f y = x := by
    cases i
    · obtain ⟨a,rfl⟩ := hx; exact ⟨l a,⟨a,rfl⟩,rfl⟩
    · obtain ⟨a,rfl⟩ := hx; exact ⟨r a,⟨a,rfl⟩,rfl⟩
  intro i x hx
  suffices ∃ y, Alternating τ (sides l r) i y ∧ f y = x by
    obtain ⟨y,hy,rfl⟩ := this
    rw [ht]; exact h hy
  induction hx with
  | single j a ha z =>
    obtain ⟨y,hy,rfl⟩ := lift j a ha
    exact ⟨y,.single j y hy ((ht y).symm.trans z),rfl⟩
  | @cons j k w a ha z ne _ ih =>
    obtain ⟨y,hy,rfl⟩ := lift j a ha
    obtain ⟨b,hb,rfl⟩ := ih
    exact ⟨y*b,.cons y hy ((ht y).symm.trans z) ne hb,map_mul f y b⟩

end
end Microstates.FreePair
