import FreeComplements.Operator.KernelProjection
import FreeComplements.Operator.FoxRightInverse

/-! # The concrete Fox kernel projection -/
namespace FreeComplements
open Complementation
variable {n : ℕ} {g : FreeGroup (Fin n)}

noncomputable def foxKernelProjection (hg : RootFree g) :
    PiLp 2 (fun _ : Fin n => GroupHilbert (FreeGroup (Fin n))) →L[ℂ]
      PiLp 2 (fun _ : Fin n => GroupHilbert (FreeGroup (Fin n))) :=
  rowKernelProjection (foxRow g) (foxInverse hg).val

/-- The projection uses the same exact right inverse as the unit-charge construction. -/
theorem foxKernelProjection_eq (hg : RootFree g) :
    foxKernelProjection hg = 1 - (foxRightInverse hg).comp (foxRow g) := rfl

/-- Actual projection and range/kernel identities for every root-free Fox row. -/
theorem foxKernelProjection_properties (hg : RootFree g) :
    (foxKernelProjection hg).adjoint = foxKernelProjection hg ∧
    (foxKernelProjection hg).comp (foxKernelProjection hg) = foxKernelProjection hg ∧
    (foxRow g).comp (foxKernelProjection hg) = 0 ∧
    Set.range (foxKernelProjection hg) = {v | foxRow g v = 0} ∧
    {v | foxKernelProjection hg v = 0} = Set.range (foxRow g).adjoint := by
  exact ⟨rowKernelProjection_adjoint _ _ (foxInverse_spec hg).1,
    rowKernelProjection_idempotent _ _ (foxInverse_spec hg).1,
    row_comp_kernelProjection _ _ (foxInverse_spec hg).1,
    rowKernelProjection_range _ _ (foxInverse_spec hg).1,
    rowKernelProjection_kernel _ _ (foxInverse_spec hg).1⟩
end FreeComplements
