import Microstates.BundleComparison
import Microstates.FreeShuffle

/-! A free group complement of an arbitrary tracial base, specified on group elements. -/
namespace Microstates.FreeBasis
open CStarAbsorption CornerRepresentation CornerGroupClosure CornerWord ThreeSteps
open scoped ComplexOrder Classical
noncomputable section
variable {A C G H : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra C] [Group G] [Group H]
    (τ : FaithfulTracialState A) (l : C →⋆ₐ[ℂ] A) (r : G →* unitary A)

def rep : Rep (G := G) (1 : A) where
  val g := (r g).val
  one := congrArg Subtype.val (map_one r)
  mul g h := congrArg Subtype.val (map_mul r g h)
  adj g := by rw [map_inv]; rfl

def sides : Bool → Set A
  | false => Set.range l
  | true => {x | ∃ g, g ≠ 1 ∧ (r g).val = x}

structure Presents : Prop where
  trace : ∀ g, g ≠ 1 → τ.positiveMap (r g).val = 0
  free : Free τ (sides l r)
  generate : ∀ S : StarSubalgebra ℂ A, Set.range l ⊆ S →
    (∀ g, (r g).val ∈ S) → ∀ a ε, 0 < ε → ∃ y ∈ S, gap τ y a < ε

theorem reindex (h : Presents τ l r) (e : H ≃* G) :
    Presents τ l (r.comp e.toMonoidHom) := by
  have ne (g : H) (hg : g ≠ 1) : e g ≠ 1 := fun eq => hg (e.injective (eq.trans (map_one e).symm))
  refine ⟨fun g hg => h.trace _ (ne g hg),?_,?_⟩
  · have sub (i : Bool) : sides l (r.comp e.toMonoidHom) i ⊆ sides l r i := by
      cases i
      · exact Set.Subset.rfl
      · rintro _ ⟨g,hg,rfl⟩; exact ⟨e g,ne g hg,rfl⟩
    intro i x hx
    apply h.free (i := i) (w := x)
    induction hx with
    | single j a ha z => exact .single j a (sub j ha) z
    | cons a ha z neq _ ih => exact .cons a (sub _ ha) z neq ih
  · intro S hl hr
    apply h.generate S hl
    intro g
    obtain ⟨x,rfl⟩ := e.surjective g
    exact hr x

theorem closed (h : Presents τ l r) : Free τ (pair τ (rep r) (Set.range l)) := by
  have hn : τ.positiveMap 1 ≠ 0 := by rw [τ.normalized]; exact one_ne_zero
  exact CornerGroupClosure.extend τ (rep r) (S := sides l r) hn h.trace
    (fun g hg => ⟨g,hg,rfl⟩) h.free

end
end Microstates.FreeBasis
