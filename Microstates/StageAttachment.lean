import Microstates.AttachFree
import Microstates.CommonStage

/-! The iterated amalgams in the factor identification of Section 5. -/
namespace Microstates.StageAttachment
open StageModel SemidirectProduct AttachFree StagePairs CommonStage
noncomputable section

variable {K I : Type} [Group K] (D : Subgroup K)

theorem block : Attaches D.subtype (inr : K →* Stage (fun _ : I => D))
    (StageModel.letter (fun _ : I => D)) where
  commute i d := relation _ i d.property
  universal := by
    intro L _ f y h
    have hc : ∀ i : I, ∀ g ∈ D, Commute (f g) (y i) := fun i g hg => h i ⟨g,hg⟩
    let r := liftStage (fun _ : I => D) f y hc
    refine ⟨r,⟨MonoidHom.ext (lift_base _ _ _ _),lift_letter _ _ _ _⟩,?_⟩
    rintro s ⟨hs,hy⟩
    apply StageModel.unique
    · intro k
      exact (DFunLike.congr_fun hs k).trans (lift_base _ _ _ _ k).symm
    · intro i
      exact (hy i).trans (lift_letter _ _ _ _ i).symm

variable (n : ℕ)
abbrev first (_ : Fin 3) := StagePairs.D (n+3) n
abbrev Mid := Stage (first n)
abbrev second := StagePairs.D (n+3) (n+1)

def oldSide : Mid n →* G n :=
  liftStage (first n) inr (fun i => StageModel.letter (subgroups n) (i,false))
    (fun i _ h => relation (subgroups n) (i,false) h)

def base : second n →* Mid n := inr.comp (second n).subtype

theorem addSecond : Attaches (base n) (oldSide n)
    (fun i => StageModel.letter (subgroups n) (i,true)) where
  commute i d := by
    rw [base,MonoidHom.comp_apply,oldSide,lift_base]
    exact relation (subgroups n) (i,true) d.property
  universal := by
    intro L _ f y h
    let z : Fin 3 × Bool → L := fun i =>
      if i.2 then y i.1 else f (StageModel.letter (first n) i.1)
    have hc : ∀ i, ∀ g ∈ subgroups n i, Commute ((f.comp inr) g) (z i) := by
      rintro ⟨i,_|_⟩ g hg
      · exact (relation (first n) i hg).map f
      · exact h i ⟨g,hg⟩
    let r := liftStage (subgroups n) (f.comp inr) z hc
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
      exact e.trans (lift_base (subgroups n) (f.comp inr) z hc k).symm
    · rintro ⟨i,_|_⟩
      · have e := DFunLike.congr_fun hs (StageModel.letter (first n) i)
        rw [MonoidHom.comp_apply,oldSide,lift_letter] at e
        unfold r; rw [lift_letter]; exact e
      · unfold r; rw [lift_letter]; exact hy i

abbrev freshBlock := block (I := Fin 3) (StagePairs.D (n+4) (n+2))
abbrev firstBlock := block (I := Fin 3) (StagePairs.D (n+3) n)

def freshDiagram : PairAmalgam.Diagram (StagePairs.D (n+4) (n+2)) (A (n+1))
    (StagePairs.D (n+4) (n+2) × FreeGroup (Fin 3)) (P n) := diagram (freshBlock n)

def firstDiagram : PairAmalgam.Diagram (StagePairs.D (n+3) n) (A n)
    (StagePairs.D (n+3) n × FreeGroup (Fin 3)) (Mid n) := diagram (firstBlock n)

def secondDiagram : PairAmalgam.Diagram (second n) (Mid n)
    (second n × FreeGroup (Fin 3)) (G n) := diagram (addSecond n)

theorem base_injective : Function.Injective (base n) :=
  inr_injective.comp (second n).subtype_injective

end
end Microstates.StageAttachment
