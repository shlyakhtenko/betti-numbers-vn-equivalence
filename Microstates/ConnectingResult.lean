import Microstates.Passage

namespace Microstates.ConnectingResult
open StageIdentification StageModel ChooseSystem Passage
noncomputable section

def Statement : Prop :=
  (∀ n, Group.FG (G n) ∧ (∃ H : Subgroup (G n), H.Normal ∧ H.FiniteIndex ∧
    Nonempty (FreeGroup (Labels (subgroups n)) ≃* H)) ∧ Nonempty (Iso (G n) FreeTwo)) ∧
    OneStep (G := G) quotient ∧ OneStep (G := G) inclusion

theorem stages (init : Iso (G 0) FreeTwo) (onto : OneStep (G := G) quotient) (n : ℕ) :
    Nonempty (Iso (G n) FreeTwo) := by
  induction n with
  | zero => exact ⟨init⟩
  | succ n ih =>
    obtain ⟨p⟩ := ih
    obtain ⟨_,q,_,_⟩ := onto n ∅ Set.finite_empty 1 one_pos
    exact ⟨update p q⟩

theorem criterion :
    Statement ↔ Nonempty (Iso (G 0) FreeTwo) ∧
      OneStep (G := G) quotient ∧ OneStep (G := G) inclusion := by
  constructor
  · exact fun h => ⟨(h.1 0).2.2,h.2⟩
  · rintro ⟨⟨init⟩,onto,into⟩
    exact ⟨fun n => ⟨(StageFinite.stages n).1,(StageFinite.stages n).2,stages init onto n⟩,
      onto,into⟩

end
end Microstates.ConnectingResult
