import Microstates.CornerClosure
import Microstates.CyclicHaar

namespace Microstates.SupportedHaar
open ProjectionCorner CornerTrace CornerJet CornerRepresentation CStarAbsorption MatrixFrame
  MomentClosure CyclicHaar
open scoped ComplexOrder
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (s : Support A) (τ : FaithfulTracialState A) (B : StarSubalgebra ℂ A)

def liftRep (r : Rep (G := FreeGroup Unit) (1 : space s)) :
    Rep (G := FreeGroup Unit) s.p where
  val g := (r.val g).val
  one := congrArg Subtype.val r.one
  mul g h := congrArg Subtype.val (r.mul g h)
  adj g := congrArg Subtype.val (r.adj g)

def compressed : Set A := {x | ∃ b ∈ B, s.p*b*s.p = x}

theorem extract (hp : s.p ∈ B) (fr : Frame τ B) :
    ∃ (r : Rep (G := FreeGroup Unit) s.p) (y : A),
      (∀ g, g ≠ 1 → τ.positiveMap (r.val g) = 0) ∧
      CornerWord.Free τ (letters (compressed s B) r) ∧
      (∀ M : StarSubalgebra ℂ A, s.p ∈ M → y ∈ M → ∀ g, r.val g ∈ close τ M) ∧
      (∀ M : StarSubalgebra ℂ A, (∀ g, r.val g ∈ M) → y ∈ close τ M) ∧
      Frame τ (StarAlgebra.adjoin ℂ (insert y (B : Set A))) := by
  letI : Nontrivial (space s) := ⟨⟨1,0,fun e => s.ne (congrArg Subtype.val e)⟩⟩
  obtain ⟨Y,sa,hw,hf,next⟩ := CornerFrame.extract s τ B hp fr
  let r := WickBasis.row (state s τ) Y sa hw 0
  refine ⟨liftRep s r,(Y 0).val,?_,?_,?_,?_,next⟩
  · intro g ne
    change τ.positiveMap (r.val g).val = 0
    rw [restore s τ (r.val g),show (state s τ).positiveMap (r.val g) = 0 from
      CyclicHaar.trace (state s τ) Y sa hw g ne,mul_zero]
  · refine CornerClosure.move s τ _ _ ?_ (CyclicHaar.free (state s τ) (base s B hp) Y sa hw hf)
    intro i
    cases i with
    | false =>
      rintro _ ⟨b,hb,rfl⟩
      exact ⟨cut s b,B.mul_mem (B.mul_mem hp hb) hp,rfl⟩
    | true =>
      rintro _ ⟨g,ne,rfl⟩
      exact ⟨r.val g,⟨g,ne,rfl⟩,rfl⟩
  · intro M hm hy g
    exact CornerClosure.up s τ M hm (CyclicHaar.inside (state s τ) Y sa hw (base s M hm) hy g)
  · intro M hm
    have h : s.p ∈ M := (liftRep s r).one ▸ hm 1
    exact CornerClosure.up s τ M h (CyclicHaar.contains (state s τ) Y sa hw (base s M h) hm)

end
end Microstates.SupportedHaar
