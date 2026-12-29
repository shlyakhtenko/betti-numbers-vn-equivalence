import Microstates.Kernel
import Microstates.Compression
import Microstates.MatrixTrace

/-! Equivalence of the projection and column conditions in §2.1, and (2.4). -/
namespace Microstates.Columns

open Complementation FreeComplements Blocks Kernel MatrixTrace RelatorSpace

variable {F G : Type*} [Group G] [Fintype F] (q : FreeGroup F →* G) (rels : Set (FreeGroup F))
local notation "W" => PiLp 2 (fun _ : F => GroupHilbert G)
local notation "M" => (W →L[ℂ] W)
attribute [local instance] Microstates.RelatorSpace.hasProjection

theorem projection_mem : InAlgebra (projection q rels) := Kernel.block_mem q rels

theorem projection_isStar : IsStarProjection (projection q rels) :=
  isStarProjection_starProjection

/-- The column is evaluated at the identity in the group Hilbert space. -/
noncomputable def column (A : M) (j : F) : W :=
  WithLp.toLp 2 fun i => block A i j (groupDelta (1 : G))

theorem column_apply [DecidableEq F] (A : M) (j : F) :
    column A j = A (PiLp.single 2 j (groupDelta (1 : G))) := by
  apply PiLp.ext
  intro i
  exact block_apply A i j _

theorem projection_mul_iff (A : M) (hA : InAlgebra A) :
    projection q rels * A = A ↔ ∀ j, column A j ∈ space q rels := by
  classical
  constructor
  · intro h j
    rw [column_apply]
    apply Submodule.starProjection_eq_self_iff.mp
    exact DFunLike.congr_fun h _
  · intro h
    apply block_ext
    intro i j
    apply groupVonNeumann_ext ((projection_mem q rels).mul hA i j) (hA i j)
    rw [block_apply, block_apply, ContinuousLinearMap.mul_apply, ← column_apply]
    exact congrArg (fun z : W => z i) (Submodule.starProjection_eq_self_iff.mpr (h j))

/-- The positive order interval forces each column to be a regular cocycle.
The reality condition is needed only to get real-valued coefficients. -/
theorem columns (hq : Function.Surjective q) (hker : q.ker = Subgroup.normalClosure rels)
    (A : M) (hr : RealEntries A) (ha : 0 ≤ A) (hp : A ≤ projection q rels) :
    ∃ c : F → G → GroupHilbert G, ∀ j,
      IsRegularCocycle (c j) ∧
      (∀ i, c j (q (FreeGroup.of i)) = block A i j (groupDelta (1 : G))) ∧
      ∀ g h, (c j g h).im = 0 := by
  classical
  have hc (j : F) : column A j ∈ space q rels := by
    rw [column_apply]
    exact Compression.range_mem _ ha hp _
  exact Classical.axiomOfChoice fun j =>
    (real_extension q rels hq hker (hc j) (fun i g => hr i j g)).exists

end Microstates.Columns
