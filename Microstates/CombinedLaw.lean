import Microstates.CombinedRepresentation
import Microstates.CommonFreeness

/-! The combined free group has its canonical trace scaled by the corner
weight and is free from the old corner. -/
namespace Microstates.CombinedLaw
open CStarAbsorption CornerWord JointCornerWord CornerRepresentation CombinedRepresentation
open scoped ComplexOrder
noncomputable section
variable {A I J : Type} [CStarAlgebra A] [PartialOrder A] [Nonempty I] {p : A}
    (τ : FaithfulTracialState A) (S : Option I → Set A)
    (r : I → Rep (G := FreeGroup J) p)
local notation "t" => τ.positiveMap

def letters : Bool → Set A
  | false => S none
  | true => {x | ∃ g : FreeGroup (I × J), g ≠ 1 ∧ (combine r).val g = x}

variable (hr : ∀ i g, g ≠ 1 → (r i).val g ∈ S (some i) ∧ τ.positiveMap ((r i).val g) = 0)

include hr in
theorem expand {g : FreeGroup (I × J)} {i : I} (h : FreeBlocks.Reduced i g) :
    Word τ S Set.univ (some i) ((combine r).val g) ∧
    ∀ y, Word τ S Set.univ none y →
      Word τ S Set.univ (some i) ((combine r).val g * y) := by
  induction h with
  | @single i a ha =>
    rw [onRow]
    obtain ⟨hm,hz⟩ := hr i a ha
    exact ⟨.single (Set.mem_univ _) hm hz,fun _ h =>
      .cons (Set.mem_univ _) hm hz (by simp) h⟩
  | @cons i j a g ha ne _ ih =>
    rw [(combine r).mul,onRow]
    obtain ⟨hm,hz⟩ := hr i a ha
    have e : some i ≠ some j := fun eq => ne (Option.some.inj eq)
    refine ⟨.cons (Set.mem_univ _) hm hz e ih.1,?_⟩
    intro y hy
    rw [mul_assoc]
    exact .cons (Set.mem_univ _) hm hz e (ih.2 y hy)

include hr in
theorem law (hf : Joint τ S Set.univ) :
    (∀ g : FreeGroup (I × J), g ≠ 1 → t ((combine r).val g) = 0) ∧
    Free τ (letters S r) := by
  constructor
  · intro g hg
    obtain ⟨i,hi⟩ := FreeBlocks.decompose hg
    exact hf (expand τ S r hr hi).1
  · intro b x hx
    suffices h : ∃ i, (i = none ↔ b = false) ∧ Word τ S Set.univ i x by
      obtain ⟨_,_,w⟩ := h
      exact hf w
    induction hx with
    | single b a ha z =>
      cases b
      · exact ⟨none,by simp,.single (Set.mem_univ _) ha z⟩
      · obtain ⟨g,hg,rfl⟩ := ha
        obtain ⟨i,hi⟩ := FreeBlocks.decompose hg
        exact ⟨some i,by simp,(expand τ S r hr hi).1⟩
    | @cons b c w a ha z ne _ ih =>
      obtain ⟨i,hi,h⟩ := ih
      cases b <;> cases c
      · exact (ne rfl).elim
      · exact ⟨none,by simp,.cons (Set.mem_univ _) ha z
          (fun e => ne (hi.mp e.symm).symm) h⟩
      · have eq := hi.mpr rfl
        subst i
        obtain ⟨g,hg,rfl⟩ := ha
        obtain ⟨j,hj⟩ := FreeBlocks.decompose hg
        exact ⟨some j,by simp,(expand τ S r hr hj).2 w h⟩
      · exact (ne rfl).elim

end
end Microstates.CombinedLaw
