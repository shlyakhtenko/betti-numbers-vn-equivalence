import Microstates.FreePair
import Microstates.AmalgamShuffle
import Microstates.CopyDensity

namespace Microstates.BasisFromCopy
open CStarAbsorption Complementation StageIdentification CanonicalTrace FreeBasis CornerWord
  ThreeSteps WordAAP StageTests CopyDensity
open scoped ComplexOrder Classical
noncomputable section
variable {A C G : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra C] [Group G] (τ : FaithfulTracialState A) (l : C →⋆ₐ[ℂ] A)
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)

set_option maxHeartbeats 1600000 in
theorem present (r : Alg G →⋆ₐ[ℂ] A)
    (ht : ∀ a, τ.positiveMap (r a) = (state G).positiveMap a)
    (hf : FreePair.Independent τ l r)
    (gen : ∀ S : StarSubalgebra ℂ A, Set.range l ⊆ S → Set.range r ⊆ S →
      ∀ a ε, 0 < ε → ∃ y ∈ S, gap τ y a < ε) :
    Presents τ l (units r) := by
  refine ⟨CopyDensity.character τ r ht,?_,?_⟩
  · have sub (i : Bool) : sides l (units r) i ⊆ FreePair.sides l r i := by
      cases i
      · exact Set.Subset.rfl
      · rintro _ ⟨g,_,rfl⟩; exact ⟨(regular G g).val,rfl⟩
    intro i x hx
    apply hf (i := i) (w := x)
    induction hx with
    | single j a ha z => exact .single j a (sub j ha) z
    | cons a ha z ne _ ih => exact .cons a (sub _ ha) z ne ih
  · intro S hl hr a ε he
    have old : Set.range l ⊆ BoundedClosure.algebra τ S :=
      fun _ hx => BoundedClosure.inc τ S (hl hx)
    have new : Set.range r ⊆ BoundedClosure.algebra τ S := by
      intro x hx δ hd
      obtain ⟨c,hc⟩ := CopyDensity.total τ r ht (Set.Subset.refl _) x hx δ hd
      refine ⟨eval (units r) c,?_,hc⟩
      unfold eval Finsupp.sum
      exact S.sum_mem fun g _ => S.smul_mem (hr g) _
    obtain ⟨y,hy,gy⟩ := gen _ old new a _ (half_pos he)
    obtain ⟨x,hx,gx⟩ := hy _ (half_pos he)
    exact ⟨x,hx,(triangle _ _ _ _).trans_lt ((add_lt_add gx gy).trans_eq (add_halves ε))⟩

end
end Microstates.BasisFromCopy
