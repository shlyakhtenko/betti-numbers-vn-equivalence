import Microstates.EqualSupports
import Microstates.AttachmentReduction

/-! In the second attachment the old algebra is already a factor.
The equal-weight summands can therefore be placed in one corner. -/
namespace Microstates.SingleCornerStage
set_option Elab.async false
open CStarAbsorption Complementation StageIdentification CanonicalTrace PairAmalgam
  AttachmentModel GroupAttachments StageAttachment StagePairs StageModel AttachmentReduction FreeICC
open scoped ComplexOrder Classical
noncomputable section
attribute [-instance] groupOperatorStarOrderedRing groupOperatorSpectralOrder
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)

variable {D P H G : Type} [CommGroup D] [Fintype D] [Group P] [Group H] [Group G]
    (m : Diagram D P (D × H) G) (L : Type) [Group L]

def Single : Prop := ∃ a : Alg P,
  Realizes (state P) (state H) (fun _ : AddChar (Additive D) ℂ => a)
    (fun _ => (Fintype.card D : ℂ)⁻¹) (state L)

theorem criterion (icc : ∀ x : P, x ≠ 1 → (conjugates x).Infinite)
    (h : GroupAttachments.Stage m) : HasStage m L ↔ Single (D := D) (P := P) (H := H) L := by
  constructor
  · intro k
    exact ⟨projection m 1,EqualSupports.common icc k 1⟩
  · rintro ⟨a,ha⟩
    exact EqualSupports.replaceSupports icc ha (EqualSupports.support h)

theorem mid_icc (n : ℕ) (x : Mid n) (hx : x ≠ 1) : (conjugates x).Infinite := by
  haveI : Nontrivial (Labels (first n)) :=
    ⟨⟨⟨0,↑(1 : A n)⟩,⟨1,↑(1 : A n)⟩,fun he =>
      (by decide : (0 : Fin 3) ≠ 1) (congrArg (fun t => t.1) he)⟩⟩
  apply StageICC.icc (first n) _ x hx
  intro k hk
  letI := StageCosets.faithful (show n < n+3 by omega)
  apply FaithfulSMul.eq_of_smul_eq_smul (α := A n ⧸ StagePairs.D (n+3) n)
  intro z
  rw [one_smul]
  have he := hk ⟨0,z⟩
  exact (Sigma.mk.inj he).2 |> eq_of_heq

attribute [local instance] StageSplit.ab StageSplit.finiteBase

def Common (n : ℕ) : Prop :=
  Single (D := second n) (P := Mid n) (H := FreeGroup (Fin 3)) L

theorem reduce (n : ℕ) : HasStage (secondDiagram n) L ↔ Common L n :=
  criterion _ L (mid_icc n) (GroupAttachments.secondStage n)

theorem realize (n : ℕ) : Common (StageModel.G n) n :=
  (reduce _ n).mp (GroupAttachments.secondStage n)

theorem connecting
    (scalar : ∀ n, HasReference Passage.FreeTwo (A n))
    (fresh : ∀ n, HasStage (freshDiagram n) Passage.FreeTwo)
    (finalStage : ∀ n, Common Passage.FreeTwo n) : ConnectingResult.Statement :=
  AttachmentReduction.connecting ⟨scalar,fresh,fun n => (reduce _ n).mpr (finalStage n)⟩

end
end Microstates.SingleCornerStage
