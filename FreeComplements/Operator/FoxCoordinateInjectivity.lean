import FreeComplements.Operator.FreeGroupInjectivity
import FreeComplements.Operator.KernelCoordinateCompletion
import FreeComplements.Operator.FoxKernelProjection
import FreeComplements.Operator.FoxDisplacement

/-!
# Deleted Fox columns and injective kernel coordinates

Blueprint C02, using analytic free-group convolution injectivity (AZ06)
and the actual coordinate-projection theorem (C01).
-/

namespace FreeComplements
open Complementation CStarAbsorption

noncomputable local instance foxCoordinateOperatorOrder (G : Type*) :
    PartialOrder (GroupHilbert G →L[ℂ] GroupHilbert G) :=
  ContinuousLinearMap.instLoewnerPartialOrder

variable {I : Type*} [DecidableEq I] [Fintype I]

theorem fox_deletedAdjointCoordinates_injective (g : FreeGroup I) (j : I)
    (h : ∃ i : I, i ≠ j ∧ foxDerivative i g ≠ 0) :
    Function.Injective (deletedAdjointCoordinates (foxRow g) j) := by
  obtain ⟨i, hij, hi⟩ := h
  intro ξ η he
  apply freeGroup_groupRingRegular_adjoint_injective (foxDerivative i g) hi
  have hc := congrFun he ⟨i, hij⟩
  simpa only [deletedAdjointCoordinates, foxRow_adjoint_apply] using hc

theorem fox_deletedColumnRow_adjoint_injective (g : FreeGroup I) (j : I)
    (h : ∃ i : I, i ≠ j ∧ foxDerivative i g ≠ 0) :
    Function.Injective (deletedColumnRow (foxRow g) j).adjoint :=
  (deletedColumnRow_adjoint_injective_iff (foxRow g) j).mpr
    (fox_deletedAdjointCoordinates_injective g j h)

theorem fox_rowKernelCoordinate_full (g : FreeGroup I) (j : I)
    (B : GroupHilbert (FreeGroup I) →L[ℂ] GroupHilbert (FreeGroup I))
    (hB : ((foxRow g).comp (foxRow g).adjoint).comp B = 1)
    (h : ∃ i : I, i ≠ j ∧ foxDerivative i g ≠ 0) :
    0 ≤ projectionCompression (rowKernelProjection (foxRow g) B) (coordinateEmbedding j) ∧
      ‖projectionCompression (rowKernelProjection (foxRow g) B) (coordinateEmbedding j)‖ ≤ 1 ∧
      Function.Injective
        (projectionCompression (rowKernelProjection (foxRow g) B) (coordinateEmbedding j)) ∧
      DenseRange ((PiLp.proj 2 (fun _ : I => GroupHilbert (FreeGroup I)) j).comp
        (rowKernelProjection (foxRow g) B)) :=
  rowKernelCoordinate_full (foxRow g) B j hB (fox_deletedColumnRow_adjoint_injective g j h)

omit [DecidableEq I] [Fintype I] in
theorem foxKernelCoordinate_full {n : ℕ} {g : FreeGroup (Fin n)} (hg : RootFree g)
    (j : Fin n) (h : ∃ i : Fin n, i ≠ j ∧ foxDerivative i g ≠ 0) :
    0 ≤ projectionCompression (foxKernelProjection hg) (coordinateEmbedding j) ∧
      ‖projectionCompression (foxKernelProjection hg) (coordinateEmbedding j)‖ ≤ 1 ∧
      Function.Injective
        (projectionCompression (foxKernelProjection hg) (coordinateEmbedding j)) ∧
      DenseRange ((PiLp.proj 2 (fun _ : Fin n => GroupHilbert (FreeGroup (Fin n))) j).comp
        (foxKernelProjection hg)) :=
  fox_rowKernelCoordinate_full g j (foxInverse hg).val (foxInverse_spec hg).1 h

end FreeComplements
