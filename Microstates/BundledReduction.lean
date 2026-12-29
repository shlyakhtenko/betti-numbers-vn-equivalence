import Microstates.BundleComparison
import Microstates.BundleApplications
import Microstates.SingleCornerStage

namespace Microstates.BundledReduction
set_option Elab.async false
open CStarAbsorption Complementation StageIdentification CanonicalTrace StagePairs StageModel
  StageAttachment SingleCornerStage BundledCorner AttachmentReduction ShuffleDiagram
open scoped Classical ComplexOrder
noncomputable section
attribute [-instance] groupOperatorStarOrderedRing groupOperatorSpectralOrder
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)

attribute [local instance] StageSplit.ab StageSplit.finiteBase
set_option maxHeartbeats 1800000

variable (L : Type) [Group L]

theorem identify {X Y G : Type} [Group X] [Group Y] [Group G]
    {p : Alg X} {w : ℂ} (hw : w ≠ 0)
    (h : Bundled (state X) p w (state Y) G)
    (k : Bundled (state X) p w (state L) G) : Nonempty (Iso Y L) := by
  obtain ⟨e,he⟩ := BundleComparison.compare (state Y) (state L) hw
    (traceGNSInclusion_surjective_of_normal (groupVonNeumannAlgebra Y) (state Y)
      (CanonicalTrace.normal Y))
    (traceGNSInclusion_surjective_of_normal (groupVonNeumannAlgebra L) (state L)
      (CanonicalTrace.normal L)) h k
  exact ⟨⟨e,he⟩⟩

def Final (n : ℕ) : Prop :=
  Bundled (state (Mid n)) (GroupAttachments.projection (secondDiagram n) 1)
    (Fintype.card (second n) : ℂ)⁻¹ (state L)
    (FreeGroup (AddChar (Additive (second n)) ℂ × Fin 3))

theorem actual (n : ℕ) : Final (StageModel.G n) n :=
  bundle (EqualSupports.common (mid_icc n) (GroupAttachments.secondStage n) 1)

theorem stage (n : ℕ) (h : Final L n) : Nonempty (Iso (StageModel.G n) L) := by
  have hn : (Fintype.card (second n) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact identify L (inv_ne_zero hn) (actual n) h

structure Models : Prop where
  scalar : ∀ n, Bundled (state (A n)) 1 1 (state L) (FreeGroup (Unit × ℕ))
  fresh : ∀ n, HasStage (freshDiagram n) L
  finalStage : ∀ n, Final L n

theorem models (h : Models L) : AbsoluteStage.Models := by
  intro n
  obtain ⟨a⟩ := identify L one_ne_zero (BundleApplications.reference (A n)) (h.scalar n)
  obtain ⟨b⟩ := stageIso _ L (GroupAttachments.fresh n) (h.fresh n)
  obtain ⟨c⟩ := stage L n (h.finalStage n)
  exact ⟨⟨update (reverseIso b) (reverseIso a)⟩,⟨update (reverseIso c) (reverseIso a)⟩⟩

theorem connecting (h : Models Passage.FreeTwo) : ConnectingResult.Statement := by
  obtain ⟨init⟩ := stage _ 0 (h.finalStage 0)
  exact AbsoluteStage.connecting (models _ h) init

end
end Microstates.BundledReduction
