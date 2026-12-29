import Microstates.NextAmalgam
import Microstates.ConnectingMaps

namespace Microstates.StageWords
open StageModel StagePairs StageBase Transvection SemidirectProduct ConnectingMaps
  LocalInclusion StageInclusion
noncomputable section
variable (n : ℕ)

theorem identify : (NextAmalgam.right n).comp (MonoidHom.inr (Flips n) LocalWords.G) =
    wordMap n := by
  apply StageModel.unique
  · intro k
    change NextAmalgam.right n (1,inr k) = InjectiveStep.step n (localMap n (inr k))
    rw [NextAmalgam.right_base,LocalInclusion.base,InjectiveStep.base]
    simp [inc,combine]
  · intro j
    change NextAmalgam.right n (1,letter LocalWords.family j) =
      InjectiveStep.step n (localMap n (letter LocalWords.family j))
    rw [NextAmalgam.right_letter,LocalInclusion.generator,kept,InjectiveStep.generators]
    simp [InjectiveStep.twist,InjectiveStep.flip,old]

theorem word (x : LocalWords.G) : NextAmalgam.right n (1,x) = wordMap n x :=
  DFunLike.congr_fun (identify n) x

end
end Microstates.StageWords
