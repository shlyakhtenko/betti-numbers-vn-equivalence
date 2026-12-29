import Microstates.Coboundary
import Microstates.ColumnMap
import Microstates.Columns
import Microstates.OrthogonalSplit

/-! The reduced first cohomology and the dimension formula (2.3).
We use the Hilbert space model of the quotient by the closure of the coboundaries. -/
namespace Microstates.Dimension

open Complementation RelatorSpace Coboundary MatrixTrace Kernel
open scoped InnerProductSpace

variable {G F : Type*} [Group G] [Fintype F] (q : FreeGroup F →* G) (rels : Set (FreeGroup F))
local notation "W" => PiLp 2 (fun _ : F => GroupHilbert G)

theorem boundary_hasProjection : (closureRange q).HasOrthogonalProjection := by
  letI : CompleteSpace (closureRange q) := (Coboundary.closed q).completeSpace_coe
  exact Submodule.HasOrthogonalProjection.ofCompleteSpace _

attribute [local instance] boundary_hasProjection Microstates.RelatorSpace.hasProjection
  Microstates.OrthogonalSplit.hasProjection

omit [Fintype F] in
theorem space_all_relations (hq : Function.Surjective q)
    (hker : q.ker = Subgroup.normalClosure rels) :
    space q rels = space q (q.ker : Set (FreeGroup F)) := by
  ext x
  exact (mem_iff q rels hq hker x).trans
    (mem_iff q _ hq (Subgroup.normalClosure_eq_self q.ker).symm x).symm

/-- The reduced first cohomology for the generating tuple q. All relations are
used in its definition, regardless of any finite presentation. -/
noncomputable def harmonic : Submodule ℂ W :=
  space q (q.ker : Set (FreeGroup F)) ⊓ (closureRange q)ᗮ

theorem harmonic_eq (hq : Function.Surjective q)
    (hker : q.ker = Subgroup.normalClosure rels) :
    harmonic q = space q rels ⊓ (ContinuousLinearMap.adjoint (boundary q)).ker := by
  rw [harmonic, space_all_relations q rels hq hker, Coboundary.orthogonal]

theorem harmonic_hasProjection : (harmonic q).HasOrthogonalProjection :=
  OrthogonalSplit.hasProjection (space q (q.ker : Set (FreeGroup F))) (closureRange q)

attribute [local instance] harmonic_hasProjection

/-- Von Neumann dimension of reduced first cohomology in the given generating tuple. -/
noncomputable def firstBetti : ℝ := tr (harmonic q).starProjection

theorem split (hq : Function.Surjective q) (hker : q.ker = Subgroup.normalClosure rels) :
    projection q rels = (closureRange q).starProjection + (harmonic q).starProjection := by
  unfold projection
  simp only [space_all_relations q rels hq hker]
  exact OrthogonalSplit.projection_split _ _ (Coboundary.subset q _ hq
    (Subgroup.normalClosure_eq_self q.ker).symm)

variable [Infinite G]

theorem boundary_projection (hq : Function.Surjective q) :
    InAlgebra (closureRange q).starProjection ∧ tr (closureRange q).starProjection = 1 := by
  obtain ⟨U, hr, hU⟩ := ColumnMap.exists_polar (D := boundary q)
    (intertwine q) (Coboundary.injective q hq)
  rw [← coe_closureRange q] at hr
  rw [OrthogonalSplit.projection_of_isometry _ U hr]
  refine ⟨?_, tr_isometry U hU⟩
  intro i j
  let V := fun k : F => (PiLp.proj 2 (fun _ : F => GroupHilbert G) k).comp U.toContinuousLinearMap
  let LG := (groupVonNeumannAlgebra G).toStarSubalgebra
  have hs : star (V j) ∈ LG := star_mem (show V j ∈ LG from hU j)
  have hv : V i * star (V j) ∈ LG := LG.mul_mem (hU i) hs
  unfold V at hv
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp] at hv
  exact hv

theorem harmonic_mem (hq : Function.Surjective q) :
    InAlgebra (harmonic q).starProjection := by
  have h := split q _ hq (Subgroup.normalClosure_eq_self q.ker).symm
  rw [eq_comm, ← eq_sub_iff_add_eq'] at h
  rw [h]
  exact (Columns.projection_mem q _).sub (boundary_projection q hq).1

/-- Equation (2.3) does not require the range of the coboundary map to be closed. -/
theorem dimension (hq : Function.Surjective q) (hker : q.ker = Subgroup.normalClosure rels) :
    tr (projection q rels) = 1 + firstBetti q := by
  rw [split q rels hq hker, tr_add, (boundary_projection q hq).2]
  rfl

end Microstates.Dimension
