import Microstates.RowClosure
import Microstates.CombinedLaw

/-! Replace the individual copies on one support by a single free group
with the product index set. The new generators still generate in L². -/
namespace Microstates.BundledCorner
open CStarAbsorption Complementation StageIdentification CanonicalTrace WordAAP ThreeSteps
  CornerRepresentation CornerGroupClosure CombinedRepresentation CommonFreeness CornerWord
open scoped ComplexOrder Classical
noncomputable section
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)
variable {A C G I J : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra C] [PartialOrder C] [Group G]
set_option maxHeartbeats 1800000

def fromCopy {p : A} (f : Alg G →ₗ[ℂ] A) (hp : f 1 = p)
    (hm : ∀ x y, f (x*y) = f x * f y) (hs : ∀ x, f (star x) = star (f x)) :
    Rep (G := G) p where
  val g := f (regular G g).val
  one := by rw [map_one]; exact hp
  mul g h := by rw [map_mul]; exact hm _ _
  adj g := by rw [← hs,map_inv]; rfl

def Bundled (γ : FaithfulTracialState C) (p : C) (w : ℂ)
    (τ : FaithfulTracialState A) (H : Type) [Group H] : Prop :=
  ∃ (l : C →⋆ₐ[ℂ] A) (r : Rep (G := H) (l p)),
    (∀ x, τ.positiveMap (l x) = γ.positiveMap x) ∧
    (∀ g, τ.positiveMap (r.val g) = if g = 1 then w else 0) ∧
    Free τ (pair τ r {x | ∃ a ∈ l.range, l p*a*l p = x}) ∧
    ∀ S : StarSubalgebra ℂ A, Set.range l ⊆ S → space τ r ⊆ S →
      ∀ a ε, 0 < ε → ∃ y ∈ S, gap τ y a < ε

theorem bundle [Fintype I] [Nonempty I] {γ : FaithfulTracialState C} {p : C} {w : ℂ}
    {τ : FaithfulTracialState A}
    (h : AttachmentModel.Realizes γ (state (FreeGroup J)) (fun _ : I => p) (fun _ => w) τ) :
    Bundled γ p w τ (FreeGroup (I × J)) := by
  obtain ⟨l,f,hf,hl,hp,ht⟩ := h
  let r := fun i => fromCopy (f i) (hp i).symm (hf.mult i) (hf.adj i)
  let k : I := Classical.choice ‹Nonempty I›
  have nz : τ.positiveMap (l p) ≠ 0 := by rw [hp k]; exact hf.weight k
  have hj := joint τ l.range (l p) f ⟨p,rfl⟩ (idem (r k))
    (fun i => (hp i).symm) hf.mult hf.free
  have hr : ∀ i g, g ≠ 1 → (r i).val g ∈ sides l.range (l p) f (some i) ∧
      τ.positiveMap ((r i).val g) = 0 := by
    intro i g hg
    refine ⟨⟨(regular (FreeGroup J) g).val,rfl⟩,?_⟩
    change τ.positiveMap (f i (regular (FreeGroup J) g).val) = 0
    rw [ht,character,if_neg hg,mul_zero]
  obtain ⟨hz,hh⟩ := CombinedLaw.law τ _ r hr hj
  refine ⟨l,combine r,hl,?_,?_,?_⟩
  · intro g
    by_cases hg : g = 1
    · rw [if_pos hg,hg,(combine r).one,hp k,ht]
      rw [(state (FreeGroup J)).normalized,mul_one]
    · rw [if_neg hg]; exact hz g hg
  · exact CornerGroupClosure.extend τ (combine r)
      (S := CombinedLaw.letters (sides l.range (l p) f) r) nz hz (fun g hg => ⟨g,hg,rfl⟩) hh
  · intro S hS hR
    apply hf.generate S hS
    intro i
    exact Set.Subset.trans (RowClosure.contains τ (combine r) (f i) w (hf.mult i)
      (hf.adj i) (ht i) (FreeBlocks.row i) (onRow r i)) hR

end
end Microstates.BundledCorner
