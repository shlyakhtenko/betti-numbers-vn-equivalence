import Microstates.StageWords
import Microstates.FreshStage

namespace Microstates.StageTail
open StageModel StagePairs StageBase Transvection SemidirectProduct ConnectingMaps
  LocalInclusion StageInclusion CommonStage StageBridge
noncomputable section
variable (n : ℕ)

structure Choice (r : G n →* G (n+1)) (D : (G n →* G (n+1)) → Prop) where
  tail : Fin 3 → CommonStage.P n
  base : ∀ k : A n, r (inr k) = inr (iota n k)
  image : ∀ j, r (old n j) = NextAmalgam.left n (tail j)
  change : ∀ w : Fin 3 → LocalWords.G, ∃ s : G n →* G (n+1), D s ∧
    (∀ k : A n, s (inr k) = inr (iota n k)) ∧
    (∀ j, s (kept n j) = old (n+1) j) ∧
    ∀ j, s (old n j) = wordMap n (w j) * r (old n j)

theorem same : (includeNext n).comp (NextAmalgam.left n) = includeP n := by
  apply StageModel.unique
  · intro k
    rw [MonoidHom.comp_apply,NextAmalgam.left_base,FreshStage.next_base,includeP,
      StageUnion.left_base]
  · intro j
    rw [MonoidHom.comp_apply,NextAmalgam.left_letter,kept,includeNext,lift_letter,
      includeP,StageUnion.left_letter]
    rfl

def ontoChoice : Choice n (SurjectiveStep.step n)
    (fun s => (∀ k : A n, s (inr k) = inr (iota n k)) ∧ Function.Surjective s) where
  tail j := inr (bridge n) * letter (fresh n) j
  base := SurjectiveStep.base n
  image j := by
    rw [map_mul,NextAmalgam.left_base,NextAmalgam.left_letter,old,SurjectiveStep.generators]
    rfl
  change w := by
    have h := fun k => (on_base n w k).1
    refine ⟨onto n w,⟨h,(properties n w).1⟩,h,fun j => (on_kept n w j).1,?_⟩
    intro j
    rw [(on_old n w j).1,old,SurjectiveStep.generators]
    rfl

def intoChoice : Choice n (InjectiveStep.step n)
    (fun s => (∀ k : A n, s (inr k) = inr (iota n k)) ∧ Function.Injective s ∧
      ¬ Function.Surjective s) where
  tail j := inr (bridge n) * letter (fresh n) j * (inr (bridge n))⁻¹
  base := InjectiveStep.base n
  image j := by
    rw [map_mul,map_mul,map_inv,NextAmalgam.left_base,NextAmalgam.left_letter,old,
      InjectiveStep.generators]
    rfl
  change w := by
    have h := fun k => (on_base n w k).2
    refine ⟨into n w,⟨h,(properties n w).2⟩,h,fun j => (on_kept n w j).2,?_⟩
    intro j
    rw [(on_old n w j).2,old,InjectiveStep.generators]
    rfl

end
end Microstates.StageTail
