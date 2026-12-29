import Microstates.Support
import Microstates.Dimension

/-! The rank convention at the end of §2.1. The right support is the
orthogonal complement of the kernel. The absolute value has the same kernel. -/
namespace Microstates.Rank

open Complementation MatrixTrace Kernel Dimension

variable {G I : Type*} [Group G] [Fintype I]
local notation "W" => PiLp 2 (fun _ : I => GroupHilbert G)
local notation "M" => (W →L[ℂ] W)

noncomputable def rank (A : M) : ℝ := tr (Support.projection A)

theorem ker_abs {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →L[ℂ] H) :
    (CFC.sqrt (star A * A)).ker = A.ker := by
  ext x
  change CFC.sqrt (star A * A) x = 0 ↔ A x = 0
  have hn : ‖CFC.sqrt (star A * A) x‖ = ‖A x‖ := Polar.norm_sqrt_adjoint_comp A x
  exact norm_eq_zero.symm.trans ((iff_of_eq (congrArg (fun r : ℝ => r = 0) hn)).trans norm_eq_zero)

theorem rank_eq [Infinite G] (q : FreeGroup I →* G) (rels : Set (FreeGroup I))
    (hq : Function.Surjective q) (hker : q.ker = Subgroup.normalClosure rels)
    {A : M} (hs : Support.projection A = projection q rels) :
    rank A = 1 + firstBetti q := by
  rw [rank, hs, dimension q rels hq hker]

end Microstates.Rank
