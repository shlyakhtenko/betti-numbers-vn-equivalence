import Microstates.TracialDiagram
import Microstates.ShuffleDiagram

/-! The free product used for the reference model in the shuffle. -/
namespace Microstates.ScalarDiagram
open Monoid.Coprod PairAmalgam TracialDiagram ShuffleDiagram
variable (P Q : Type) [Group P] [Group Q]

def model : Diagram Unit P Q (Monoid.Coprod P Q) where
  a := 1
  b := 1
  p := inl
  q := inr
  agree _ := by simp
  glue := by
    intro L _ u v _
    exact ⟨lift u v,⟨rfl,rfl⟩,fun _ h => hom_ext h.1 h.2⟩

theorem free [Countable P] [Countable Q] : Realized (model P Q) :=
  realize (model P Q) (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ _ _ => Subsingleton.elim _ _) inl_injective inr_injective

theorem reference [Finite P] : Realized (model P (FreeGroup ℕ)) := by
  letI : Countable (FreeGroup ℕ) := by unfold FreeGroup; infer_instance
  exact free _ _

end Microstates.ScalarDiagram
