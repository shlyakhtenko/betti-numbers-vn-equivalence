import Microstates.AmalgamRuns
import Microstates.FreeBasis
import Microstates.CombinedLaw

namespace Microstates.TwoBases
open CStarAbsorption CornerWord FreeBasis CombinedRepresentation ThreeSteps
open scoped ComplexOrder
noncomputable section
variable {A C : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [CStarAlgebra C]
    (τ : FaithfulTracialState A) (l : C →⋆ₐ[ℂ] A)
    (r : Bool → FreeGroup ℕ →* unitary A)

def index : ℕ ⊕ ℕ ≃ Bool × ℕ where
  toFun := Sum.elim (Prod.mk false) (Prod.mk true)
  invFun := fun (i,n) => if i then .inr n else .inl n
  left_inv := by rintro (n|n) <;> rfl
  right_inv := by rintro ⟨i,n⟩; cases i <;> rfl

def rows := fun i => rep (r i)

def combined : FreeGroup (Bool × ℕ) →* unitary A :=
  CornerRepresentation.extend (combine (rows r))

def merged := (combined r).comp (FreeGroup.freeGroupCongr index).toMonoidHom

omit [PartialOrder A] [StarOrderedRing A] in
theorem value (g : FreeGroup (Bool × ℕ)) :
    (combined r g).val = (combine (rows r)).val g := by
  simpa using CornerRepresentation.cut (combine (rows r)) g

omit [PartialOrder A] [StarOrderedRing A] in
theorem onSide (i : Bool) (x : FreeGroup ℕ) :
    (combined r (FreeBlocks.row i x)).val = (r i x).val := by
  rw [value,onRow]; rfl

omit [PartialOrder A] [StarOrderedRing A] in
theorem first (x : FreeGroup ℕ) :
    (merged r (FreeGroup.map Sum.inl x)).val = (r false x).val := by
  have eq : (FreeGroup.freeGroupCongr index).toMonoidHom.comp (FreeGroup.map Sum.inl) =
      FreeBlocks.row false := by
    apply FreeGroup.ext_hom
    intro i
    simp [FreeBlocks.row,FreeGroup.map.of,index]
  change (combined r (((FreeGroup.freeGroupCongr index).toMonoidHom.comp
    (FreeGroup.map Sum.inl)) x)).val = _
  rw [eq,onSide]

variable (P : Bool → StarSubalgebra ℂ A) (hb : ∀ i, l.range ≤ P i)
    (hr : ∀ i g, (r i g).val ∈ P i)

def diagram (hb : ∀ i, l.range ≤ P i) (hr : ∀ i g, (r i g).val ∈ P i) :
    AmalgamRuns.Data (A := A) where
  base := l.range
  factor := P
  letters i := sides l (r i) true
  old := hb
  fresh := by rintro i _ ⟨g,_,rfl⟩; exact hr i g

set_option maxHeartbeats 1200000 in
theorem assemble (ht : ∀ i g, g ≠ 1 → τ.positiveMap (r i g).val = 0)
    (hf : ∀ i, Free τ (sides l (r i)))
    (hm : Free τ (AmalgamRuns.kernel τ (diagram l r P hb hr)))
    (gen : ∀ S : StarSubalgebra ℂ A, Set.range l ⊆ S → (∀ i g, (r i g).val ∈ S) →
      ∀ a ε, 0 < ε → ∃ y ∈ S, gap τ y a < ε) :
    Presents τ l (merged r) := by
  let D := diagram l r P hb hr
  have each (i : Bool) : Free τ (AmalgamRuns.row D i) := by
    have eq : AmalgamRuns.row D i = sides l (r i) := by funext b; cases b <;> rfl
    rw [eq]; exact hf i
  have hj := AmalgamRuns.joint τ D each hm
  obtain ⟨hz,ff⟩ := CombinedLaw.law τ (AmalgamRuns.family D) (rows r)
    (fun i g hg => ⟨⟨g,hg,rfl⟩,ht i g hg⟩) hj
  apply reindex τ l (combined r) _ (FreeGroup.freeGroupCongr index)
  refine ⟨fun g hg => by rw [value]; exact hz g hg,?_,?_⟩
  · have eq : sides l (combined r) = CombinedLaw.letters (AmalgamRuns.family D) (rows r) := by
      funext b
      cases b
      · rfl
      · simp only [sides,CombinedLaw.letters,value]
    rw [eq]; exact ff
  · intro S hl hs
    apply gen S hl
    intro i g
    rw [← onSide r i g]
    exact hs _

end
end Microstates.TwoBases
