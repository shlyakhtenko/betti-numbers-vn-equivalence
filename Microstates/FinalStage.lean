import Microstates.CharacterBundle
import Microstates.RankChange
import Microstates.RankIso

namespace Microstates.FinalStage
open CStarAbsorption Complementation StageIdentification CanonicalTrace FreeICC
  BundledCorner StageComplement BasisTransport CharacterBlocks PairAmalgam
  AttachmentReduction GroupAttachments
open scoped ComplexOrder Classical
noncomputable section
attribute [-instance] groupOperatorStarOrderedRing groupOperatorSpectralOrder
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)
set_option maxHeartbeats 2800000

theorem identify {D P G : Type} [CommGroup D] [Fintype D] [Group P] [Group G]
    (m : Diagram D P (D × FreeGroup (Fin 3)) G) (ha : Function.Injective m.a)
    (stage : Stage m) (icc : ∀ x : P, x ≠ 1 → (conjugates x).Infinite)
    (fr : HasFrame P) : Nonempty (Iso G F) := by
  obtain ⟨v⟩ := RankIso.countable (Fin 3)
  let r := reverseIso v
  let p := projection m
  let w := (Fintype.card D : ℂ)⁻¹
  have actual : AttachmentModel.Realizes (state P) (state F) p (fun _ => w) (state G) :=
    RankChange.replace stage r.e r.trace
  let u : Multiplicative (Additive D) →* unitary (Alg P) := (regular P).comp m.a
  have z (d : Additive D) (ne : d ≠ 0) :
      (state P).positiveMap (u (Multiplicative.ofAdd d)).val = 0 := by
    change (state P).positiveMap (regular P (m.a d.toMul)).val = 0
    rw [character,if_neg]
    intro eq
    exact ne (ha (eq.trans (map_one m.a).symm))
  have nw : w ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have target := CharacterBundle.realize (J := AddChar (Additive D) ℂ × ℕ) icc fr u z 1
  rw [Fintype.card_congr (Additive.toMul : Additive D ≃ D)] at target
  exact BundledReduction.identify F nw (bundle (EqualSupports.common icc actual 1)) target

attribute [local instance] StageSplit.ab StageSplit.finiteBase

theorem second (n : ℕ) : Nonempty (Iso (StageModel.G n) F) :=
  identify (StageAttachment.secondDiagram n) (StageAttachment.base_injective n)
    (GroupAttachments.secondStage n) (SingleCornerStage.mid_icc n) (StageComplement.initial n)

theorem connecting (fresh : ∀ n, Nonempty (Iso (CommonStage.P n) F)) :
    ConnectingResult.Statement := by
  have models : AbsoluteStage.Models := by
    intro n
    obtain ⟨a⟩ := ScalarReference.reference (StagePairs.A n)
    obtain ⟨b⟩ := fresh n
    obtain ⟨c⟩ := second n
    exact ⟨⟨update (reverseIso b) (reverseIso a)⟩,⟨update (reverseIso c) (reverseIso a)⟩⟩
  obtain ⟨init⟩ := second 0
  obtain ⟨rank⟩ := RankIso.two
  exact AbsoluteStage.connecting models (update (reverseIso rank) (reverseIso init))

end
end Microstates.FinalStage
