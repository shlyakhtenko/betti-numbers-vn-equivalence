import Microstates.StageAttachment

namespace Microstates.DoubleAttachment
open StageModel SemidirectProduct AttachFree StagePairs CommonStage
noncomputable section
variable (n : ℕ)
abbrev twice (_ : Fin 3 × Bool) := D (n+4) (n+2)
abbrev Big := Stage (twice n)
abbrev group := D (n+4) (n+2)

def oldSide : P n →* Big n :=
  liftStage (fresh n) inr (fun i => StageModel.letter (twice n) (i,false))
    (fun i _ h => relation (twice n) (i,false) h)

def base : group n →* P n := inr.comp (group n).subtype

theorem addSecond : Attaches (base n) (oldSide n)
    (fun i => StageModel.letter (twice n) (i,true)) where
  commute i d := by
    rw [base,MonoidHom.comp_apply,oldSide,lift_base]
    exact relation (twice n) (i,true) d.property
  universal := by
    intro L _ f y h
    let z : Fin 3 × Bool → L := fun i =>
      if i.2 then y i.1 else f (StageModel.letter (fresh n) i.1)
    have hc : ∀ i, ∀ g ∈ twice n i, Commute ((f.comp inr) g) (z i) := by
      rintro ⟨i,_|_⟩ g hg
      · exact (relation (fresh n) i hg).map f
      · exact h i ⟨g,hg⟩
    let r := liftStage (twice n) (f.comp inr) z hc
    have hr : r.comp (oldSide n) = f := by
      apply StageModel.unique
      · intro k
        unfold r; rw [MonoidHom.comp_apply,oldSide,lift_base,lift_base]; rfl
      · intro i
        unfold r; rw [MonoidHom.comp_apply,oldSide,lift_letter,lift_letter]; rfl
    refine ⟨r,⟨hr,fun i => lift_letter _ _ _ _ (i,true)⟩,?_⟩
    rintro s ⟨hs,hy⟩
    apply StageModel.unique
    · intro k
      have e := DFunLike.congr_fun hs (inr k)
      rw [MonoidHom.comp_apply,oldSide,lift_base] at e
      exact e.trans (lift_base (twice n) (f.comp inr) z hc k).symm
    · rintro ⟨i,_|_⟩
      · have e := DFunLike.congr_fun hs (StageModel.letter (fresh n) i)
        rw [MonoidHom.comp_apply,oldSide,lift_letter] at e
        unfold r; rw [lift_letter]; exact e
      · unfold r; rw [lift_letter]; exact hy i

abbrev allBlock := StageAttachment.block (I := Fin 3 × Bool) (group n)
abbrev allDiagram := diagram (allBlock n)
abbrev addedDiagram := diagram (addSecond n)

theorem injective : Function.Injective (base n) :=
  inr_injective.comp (group n).subtype_injective

end
end Microstates.DoubleAttachment
