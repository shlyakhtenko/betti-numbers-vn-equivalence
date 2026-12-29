import Microstates.LocalInclusion

/-! Both connecting maps in (5.4), including the word factors. -/
namespace Microstates.ConnectingMaps
open StageModel StagePairs StageInclusion StageBridge Transvection LocalInclusion SemidirectProduct
noncomputable section
variable (n : ℕ)

def wordMap := (InjectiveStep.step n).comp (localMap n)

theorem faithful : Function.Injective (wordMap n) :=
  (InjectiveStep.embedding n).1.comp (LocalInclusion.injective n)

theorem agreement : (SurjectiveStep.step n).comp (localMap n) = wordMap n := by
  apply StageModel.unique
  · intro k
    rw [wordMap,MonoidHom.comp_apply,MonoidHom.comp_apply,LocalInclusion.base,
      SurjectiveStep.base,InjectiveStep.base]
  · intro j
    rw [wordMap,MonoidHom.comp_apply,MonoidHom.comp_apply,LocalInclusion.generator,kept,
      SurjectiveStep.generators,InjectiveStep.generators]
    simp [SurjectiveStep.image,InjectiveStep.twist,InjectiveStep.flip]

variable (w : Fin 3 → LocalWords.G)

def modify := change n (fun i => localMap n (w i)) (words n w)
def onto := (SurjectiveStep.step n).comp (modify n w)
def into := (InjectiveStep.step n).comp (modify n w)

theorem properties :
    Function.Surjective (onto n w) ∧ Function.Injective (into n w) ∧
      ¬ Function.Surjective (into n w) := both n _ (words n w)

theorem on_base (g : A n) :
    onto n w (inr g) = inr (iota n g) ∧ into n w (inr g) = inr (iota n g) := by
  simp only [onto,into,modify,MonoidHom.comp_apply,Transvection.base,SurjectiveStep.base,
    InjectiveStep.base,and_self]

theorem on_kept (j : Fin 3) :
    onto n w (kept n j) = old (n+1) j ∧ into n w (kept n j) = old (n+1) j := by
  simp only [onto,into,modify,MonoidHom.comp_apply,Transvection.second]
  rw [kept,SurjectiveStep.generators,InjectiveStep.generators]
  simp [SurjectiveStep.image,InjectiveStep.twist,InjectiveStep.flip,old]

theorem on_old (j : Fin 3) :
    onto n w (old n j) = wordMap n (w j) * (inr (bridge n) * kept (n+1) j) ∧
    into n w (old n j) =
      wordMap n (w j) * (inr (bridge n) * kept (n+1) j * (inr (bridge n))⁻¹) := by
  have he : SurjectiveStep.step n (localMap n (w j)) = wordMap n (w j) :=
    DFunLike.congr_fun (agreement n) (w j)
  simp only [onto,into,modify,MonoidHom.comp_apply,Transvection.first,map_mul,he]
  rw [old,SurjectiveStep.generators,InjectiveStep.generators]
  exact ⟨rfl,rfl⟩

end
end Microstates.ConnectingMaps
