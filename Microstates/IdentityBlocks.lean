import Microstates.HistoryGrid
import Microstates.BlockPast

namespace Microstates.IdentityBlocks
open CStarAbsorption BlockPast FreeConjugation BoundedClosure
open scoped ComplexOrder
noncomputable section
variable {A I : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) (D : Option I → StarSubalgebra ℂ A)

def pair (P Q : StarSubalgebra ℂ A) : Option Unit → StarSubalgebra ℂ A
  | none => P
  | some _ => Q

theorem extend {P Q : StarSubalgebra ℂ A} (h : P ≤ algebra τ Q) :
    algebra τ P ≤ algebra τ Q := by
  intro x hx
  apply WickJoint.twice τ Q
  intro ε he
  obtain ⟨y,hy,d⟩ := hx ε he
  exact ⟨y,h hy,d⟩

theorem free (hf : Free τ.positiveMap.toLinearMap D) {P Q : StarSubalgebra ℂ A}
    (hp : P ≤ D none) (hq : Q ≤ block τ D (Set.range some)) :
    Free τ.positiveMap.toLinearMap (pair (algebra τ P) (algebra τ Q)) := by
  let b : Option Unit → Set (Option I) := fun i => i.elim {none} (fun _ => Set.range some)
  have hd : Pairwise (fun i j => Disjoint (b i) (b j)) := by
    intro i j ne
    cases i <;> cases j <;> simp_all [b]
  have h : Free τ.positiveMap.toLinearMap (fun i => block τ D (b i)) :=
    WickJoint.freeClosure τ _ (BlockFree.free τ D hf b hd)
  apply HistoryGrid.sub τ h
  rintro (_|_)
  · exact extend τ (Q := BlockSpan.blockAlg D {none}) (fun _ hx =>
      inside τ D (Set.mem_singleton none) (hp hx))
  · exact extend τ (Q := BlockSpan.blockAlg D (Set.range some)) hq

end
end Microstates.IdentityBlocks
