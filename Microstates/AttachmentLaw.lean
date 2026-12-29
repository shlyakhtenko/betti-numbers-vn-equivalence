import Microstates.PairedLaw
import Microstates.SummandFree

/-! Match two free attachments over a prescribed graph of old elements. -/
namespace Microstates.AttachmentLaw
open CStarAbsorption CornerWord PairedLaw CornerMarginal SummandFree
open scoped ComplexOrder
noncomputable section
variable {A B M : Type} [CStarAlgebra A] [PartialOrder A] [CStarAlgebra B] [PartialOrder B]
    [CStarAlgebra M] (f : M →ₗ[ℂ] A) (g : M →ₗ[ℂ] B)
    (D : StarSubalgebra ℂ (A × B))

def joint := StarAlgebra.adjoin ℂ ((D : Set (A × B)) ∪ Set.range (f.prod g))

omit [PartialOrder A] [PartialOrder B] in
theorem algebraic (sf : ∀ x, f (star x) = star (f x)) (sg : ∀ x, g (star x) = star (g x))
    {x} (hx : x ∈ joint f g D) :
    x ∈ Algebra.adjoin ℂ ((D : Set (A × B)) ∪ Set.range (f.prod g)) := by
  let s := (D : Set (A × B)) ∪ Set.range (f.prod g)
  have h : s ∪ star s ⊆ s := by
    rintro a (ha | ha)
    · exact ha
    change star a ∈ s at ha
    rcases ha with ha | ⟨y,hy⟩
    · exact Or.inl (by simpa using D.star_mem' ha)
    · refine Or.inr ⟨star y,?_⟩
      have e : f.prod g (star y) = star (f.prod g y) := Prod.ext (sf y) (sg y)
      rw [e,hy,star_star]
  exact Algebra.adjoin_mono h hx

variable (τ : FaithfulTracialState A) (σ : FaithfulTracialState B)

theorem matchLaw (mf : ∀ x y, f (x*y) = f x * f y) (mg : ∀ x y, g (x*y) = g x * g y)
    (sf : ∀ x, f (star x) = star (f x)) (sg : ∀ x, g (star x) = star (g x))
    (hp : (f 1,g 1) ∈ D) (hn : τ.positiveMap (f 1) ≠ 0)
    (hold : Matches τ σ D) (hnew : ∀ x, τ.positiveMap (f x) = σ.positiveMap (g x))
    {S : Bool → Set A} {T : Bool → Set B} (hf : Free τ S) (hg : Free σ T)
    (hs : ∀ x ∈ D, f 1*x.1*f 1 ∈ S false) (ht : ∀ x ∈ D, g 1*x.2*g 1 ∈ T false)
    (h1 : ∀ x, f x ∈ S true) (h2 : ∀ x, g x ∈ T true) :
    Matches τ σ (joint f g D) := by
  let p := (f 1,g 1)
  let N : Piece p := {
    space := LinearMap.range (f.prod g)
    unit := ⟨1,rfl⟩
    mult := by
      rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
      exact ⟨x*y,Prod.ext (mf x y) (mg x y)⟩
    supp := by
      rintro _ ⟨x,rfl⟩
      exact ⟨Prod.ext (show f 1*f x = f x by rw [← mf,one_mul])
        (show g 1*g x = g x by rw [← mg,one_mul]),
        Prod.ext (show f x*f 1 = f x by rw [← mf,mul_one])
        (show g x*g 1 = g x by rw [← mg,mul_one])⟩ }
  intro z hz
  refine CornerUniqueness.unique τ σ (AlgHom.fst ℂ A B) (AlgHom.snd ℂ A B)
    D.toSubalgebra N hp hn hold ?_ hf hg ?_ ?_ (algebraic f g D sf sg hz)
  · rintro _ ⟨x,rfl⟩; exact hnew x
  · rintro (_|_) x hx
    · have e : p*x*p = x := by rw [hx.2.1,hx.2.2]
      have a := hs x hx.1
      change (p*x*p).1 ∈ S false at a
      rw [e] at a; exact a
    · obtain ⟨y,rfl⟩ := hx; exact h1 y
  · rintro (_|_) x hx
    · have e : p*x*p = x := by rw [hx.2.1,hx.2.2]
      have a := ht x hx.1
      change (p*x*p).2 ∈ T false at a
      rw [e] at a; exact a
    · obtain ⟨y,rfl⟩ := hx; exact h2 y

end
end Microstates.AttachmentLaw
