import Microstates.StagePushout
import Microstates.StageInclusion
import Microstates.Transvection

namespace Microstates.CommonStage
open StageModel StagePairs StageInclusion SemidirectProduct Transvection
noncomputable section
variable (n : ℕ)

def fresh (_ : Fin 3) : Subgroup (A (n+1)) := D (n+4) (n+2)
def previous (i : Fin 3 × Bool) : Subgroup (A (n+1)) :=
  if i.2 then D (n+4) (n+1) else D (n+4) n

theorem mapped (i : Fin 3 × Bool) : (subgroups n i).map (iota n) = previous n i := by
  unfold previous subgroups
  split <;> exact iota_D (by omega)

abbrev P := Stage (fresh n)
abbrev allLetters := StageUnion.both (fresh n) (previous n)
abbrev common := Stage (allLetters n)

def includeP : P n →* common n := StageUnion.left (fresh n) (previous n)

def includeOld : G n →* common n :=
  StagePushout.includeRight (fresh n) (subgroups n) (previous n) (iota n) (iota_injective n) (mapped n)

theorem embeddings : Function.Injective (includeP n) ∧ Function.Injective (includeOld n) :=
  ⟨StageUnion.left_injective _ _,StagePushout.injective _ _ _ _ _ _⟩

theorem base (k : A n) : includeOld n (inr k) = includeP n (inr (iota n k)) :=
  StagePushout.agrees _ _ _ _ _ _ k

theorem letters (i : Fin 3 × Bool) :
    includeOld n (letter (subgroups n) i) = letter (allLetters n) (Sum.inr i) := by
  rw [includeOld,StagePushout.includeRight,MonoidHom.comp_apply,StagePushout.generator,
    StageUnion.right_letter]

theorem amalgam {L : Type*} [Group L] (p : P n →* L) (q : G n →* L)
    (h : ∀ k : A n, p (inr (iota n k)) = q (inr k)) :
    ∃! a : common n →* L, a.comp (includeP n) = p ∧ a.comp (includeOld n) = q :=
  StagePushout.universal _ _ _ _ _ _ _ _ h

def keepIndex (i : Fin 3 × Bool) : Fin 3 ⊕ (Fin 3 × Bool) :=
  if i.2 then Sum.inl i.1 else Sum.inr (i.1,true)

theorem keep_group (i : Fin 3 × Bool) :
    subgroups (n+1) i = allLetters n (keepIndex i) := by
  rcases i with ⟨i,_|_⟩ <;> rfl

def includeNext : G (n+1) →* common n :=
  liftStage (subgroups (n+1)) inr (fun i => letter (allLetters n) (keepIndex i))
    (by
      intro i g hg
      rw [keep_group] at hg
      exact relation (allLetters n) (keepIndex i) hg)

def forget : common n →* G (n+1) :=
  liftStage (allLetters n) inr (Sum.elim (kept (n+1)) (fun i => if i.2 then old (n+1) i.1 else 1))
    (by
      rintro (j|⟨j,_|_⟩) g hg
      · exact relation (subgroups (n+1)) (j,true) hg
      · exact Commute.one_right _
      · exact relation (subgroups (n+1)) (j,false) hg)

theorem next_injective : Function.Injective (includeNext n) := by
  have e : (forget n).comp (includeNext n) = MonoidHom.id _ := by
    apply StageModel.unique
    · intro k
      rw [MonoidHom.comp_apply,includeNext,lift_base,forget,lift_base]; rfl
    · rintro ⟨i,b⟩
      rw [MonoidHom.comp_apply,includeNext,lift_letter,forget,lift_letter]
      cases b <;> rfl
  exact Function.LeftInverse.injective (g := forget n) (fun x => DFunLike.congr_fun e x)

end
end Microstates.CommonStage
