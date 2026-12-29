import Microstates.CornerFamily

namespace Microstates.StageCorners
open CornerFamily StageSplit StageAttachment
attribute [local instance] StageSplit.ab StageSplit.finiteBase

theorem fresh (n : ℕ) : Model (freshDiagram n) :=
  realize _ (fun _ => rfl) (StageFactors.fresh n) (blocks _ _ (by omega : n+2 ≤ n+4)).2

theorem initial (n : ℕ) : Model (firstDiagram n) :=
  realize _ (fun _ => rfl) (StageFactors.initial n) (blocks _ _ (by omega : n ≤ n+3)).2

theorem secondStage (n : ℕ) : Model (secondDiagram n) :=
  realize _ (fun _ => rfl) (StageFactors.secondStage n) (blocks _ _ (by omega : n+1 ≤ n+3)).2

end Microstates.StageCorners
