import Microstates.ShuffleApprox
import Microstates.StageReduction
import Microstates.ConnectingResult

namespace Microstates.RelativeStage
open StageModel StagePairs StageInclusion CommonStage SemidirectProduct PairAmalgam
  StageIdentification ShuffleDiagram ShuffleExtension
noncomputable section
variable (n : ℕ)

def diagram : Diagram (A n) (P n) (G n) (common n) where
  a := inr.comp (iota n)
  b := inr
  p := includeP n
  q := includeOld n
  agree k := (CommonStage.base n k).symm
  glue := fun p q h => CommonStage.amalgam n p q h

def Complements : Prop :=
  ∀ i, (∃ u : Iso (T (A i)) (P i), Fixed (diagram i).a u) ∧
    ∃ v : Iso (T (A i)) (G i), Fixed (diagram i).b v

set_option maxHeartbeats 4000000 in
theorem approximate (h : Complements) : StageReduction.ApproximateOld := by
  intro i E hE δ hd
  obtain ⟨⟨u,hu⟩,v,hv⟩ := h i
  letI : Fintype (A i) := Fintype.ofFinite _
  letI : Countable (P i) := StageDiagram.count (fresh i)
  letI : Countable (G i) := StageDiagram.count (subgroups i)
  obtain ⟨ψ,_,hψ⟩ := ShuffleApprox.finite (diagram i)
    (inr_injective.comp (iota_injective i)) inr_injective
    (CommonStage.embeddings i).1 (CommonStage.embeddings i).2 u v hu hv E hE hd
  exact ⟨ψ,hψ⟩

theorem connecting (h : Complements) (init : Iso (G 0) Passage.FreeTwo) :
    ConnectingResult.Statement :=
  ConnectingResult.criterion.mpr ⟨⟨init⟩,StageReduction.both (approximate h)⟩

end
end Microstates.RelativeStage
