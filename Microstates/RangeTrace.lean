import Microstates.Rectangular
import Microstates.PartialPolar
import Microstates.Support

/-!
# Range traces of rectangular operators in Lemma 2.6

The polar partial isometry intertwines the diagonal actions of the commutant.
Rectangular trace cyclicity then compares the final and initial projections,
including when the original operator has a nontrivial kernel or nonclosed range.
-/

namespace Microstates.RangeTrace

open Complementation ContinuousLinearMap Reducing Rectangular PartialPolar MatrixTrace

/-- The diagonal action as a bounded linear operator on the Hilbert direct sum. -/
noncomputable def diagMap (F : Type*) {G : Type*} (T : GroupHilbert G →L[ℂ] GroupHilbert G) :
    PiLp 2 (fun _ : F ↦ GroupHilbert G) →L[ℂ] PiLp 2 (fun _ : F ↦ GroupHilbert G) where
  toFun := diag T
  map_add' x y := PiLp.ext fun i ↦ map_add T (x i) (y i)
  map_smul' c x := PiLp.ext fun i ↦ map_smul T c (x i)
  cont := continuous_diag T

variable {G F J : Type*} [Group G] [Fintype F] [Fintype J]
local notation "HF" => PiLp 2 (fun _ : F ↦ GroupHilbert G)
local notation "HJ" => PiLp 2 (fun _ : J ↦ GroupHilbert G)
local notation "Op" => (GroupHilbert G →L[ℂ] GroupHilbert G)
variable {D U : PiLp 2 (fun _ : F ↦ GroupHilbert G) →L[ℂ] PiLp 2 (fun _ : J ↦ GroupHilbert G)}

theorem gram_commute (hD : Equivariant D) {T : Op}
    (hT : T ∈ Set.centralizer (groupStarAlgebra G : Set Op)) :
    Commute ((adjoint D).comp D) (diagMap F T) := by
  change (adjoint D).comp D * diagMap F T = diagMap F T * (adjoint D).comp D
  apply ContinuousLinearMap.ext
  exact ((adjoint_equivariant hD).comp hD) T hT

/-- Equivariance survives passage to the polar partial isometry. -/
theorem polar_equivariant (hD : Equivariant D) (hU : IsPolar D U) : Equivariant U := by
  intro T hT x
  exact hU.intertwine (B := diagMap J T) (gram_commute hD hT) (hD T hT) x

/-- Both products are in their respective matrix algebras over L(G). -/
theorem polar_products (hD : Equivariant D) (hU : IsPolar D U) :
    InAlgebra ((adjoint U).comp U) ∧ InAlgebra (U.comp (adjoint U)) := by
  have hu := polar_equivariant hD hU
  have hv := adjoint_equivariant hu
  exact ⟨(equivariant_iff_inAlgebra _).mp (hv.comp hu),
    (equivariant_iff_inAlgebra _).mp (hu.comp hv)⟩

omit [Group G] in
/-- The initial projection is the support of the Gram operator. -/
theorem gram_support (D : HF →L[ℂ] HJ) :
    Support.projection ((adjoint D).comp D) = D.kerᗮ.starProjection := by
  apply Submodule.starProjection_inj.mpr
  rw [D.ker_adjoint_comp_self]

theorem projections_mem (hD : Equivariant D) :
    InAlgebra D.kerᗮ.starProjection ∧ InAlgebra D.range.topologicalClosure.starProjection := by
  obtain ⟨U, hU⟩ := exists_polar D
  rw [← hU.initial, ← hU.final]
  exact polar_products hD hU

/-- The unnormalized traces of the range projection and the initial projection agree. -/
theorem tr_range (hD : Equivariant D) :
    tr D.range.topologicalClosure.starProjection = tr D.kerᗮ.starProjection := by
  obtain ⟨U, hU⟩ := exists_polar D
  rw [← hU.initial, ← hU.final]
  exact (Rectangular.trace_eq U (polar_equivariant hD hU)).symm

/-- This is the quantity r in Lemma 2.6 for the original relator matrix. -/
theorem tr_range_eq_complement (hD : Equivariant D) :
    tr D.range.topologicalClosure.starProjection = tr (1 - D.ker.starProjection) := by
  rw [tr_range hD, Submodule.starProjection_orthogonal']

end Microstates.RangeTrace
