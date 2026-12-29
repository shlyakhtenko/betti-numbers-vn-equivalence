import Microstates.MatrixTrace
import Microstates.Reducing

/-!
# Rectangular matrices over the group von Neumann algebra

The row and column sets of a rectangular matrix need not be in the same universe.
The two product traces use their respective unnormalized finite matrix traces.
-/

namespace Microstates.Rectangular

open Complementation ContinuousLinearMap Reducing MatrixTrace

variable {G F J : Type*} [Group G] [Fintype F] [Fintype J]
local notation "HF" => PiLp 2 (fun _ : F => GroupHilbert G)
local notation "HJ" => PiLp 2 (fun _ : J => GroupHilbert G)
local notation "Op" => (GroupHilbert G →L[ℂ] GroupHilbert G)

/-- The j,i entry is the composite of an inclusion, the map D and a projection. -/
noncomputable def entry (D : HF →L[ℂ] HJ) (j : J) (i : F) : Op :=
  (PiLp.proj 2 (fun _ : J => GroupHilbert G) j).comp
    (D.comp (adjoint (PiLp.proj 2 (fun _ : F => GroupHilbert G) i)))

/-- Intertwining the diagonal actions of the commutant. -/
def Equivariant (D : HF →L[ℂ] HJ) : Prop :=
  ∀ T ∈ Set.centralizer (groupStarAlgebra G : Set Op), ∀ x, D (diag T x) = diag T (D x)

omit [Group G] [Fintype F] in
theorem continuous_diag (T : Op) : Continuous (diag T : HF → HF) :=
  (PiLp.continuous_toLp 2 (fun _ : F => GroupHilbert G)).comp
    (continuous_pi fun i => T.continuous.comp
      (PiLp.continuous_apply 2 (fun _ : F => GroupHilbert G) i))

omit [Group G] [Fintype J] in
theorem entry_apply [DecidableEq F] (D : HF →L[ℂ] HJ) (j : J) (i : F) (x : GroupHilbert G) :
    entry D j i x = D (PiLp.single 2 i x) j := by
  rw [entry, comp_apply, comp_apply, Blocks.adjoint_proj_apply]
  rfl

omit [Group G] in
theorem entry_adjoint (D : HF →L[ℂ] HJ) (i : F) (j : J) :
    entry (adjoint D) i j = star (entry D j i) := by
  simp only [entry, star_eq_adjoint, adjoint_comp, adjoint_adjoint, comp_assoc]

omit [Group G] [Fintype J] in
theorem apply_eq_sum (D : HF →L[ℂ] HJ) (x : HF) (j : J) :
    D x j = ∑ i, entry D j i (x i) := by
  classical
  calc
    D x j = D (∑ i : F, PiLp.single 2 i (x i)) j := by rw [Blocks.sum_single]
    _ = _ := by simp only [map_sum, WithLp.ofLp_sum, Finset.sum_apply, entry_apply]

omit [Fintype J] in
theorem entry_mem (D : HF →L[ℂ] HJ) (hD : Equivariant D) (j : J) (i : F) :
    entry D j i ∈ groupVonNeumannAlgebra G := by
  classical
  change entry D j i ∈ (groupVonNeumannAlgebra G : Set Op)
  rw [groupVonNeumannAlgebra_coe]
  intro T hT
  apply ContinuousLinearMap.ext
  intro x
  rw [mul_apply, mul_apply, entry_apply, entry_apply]
  have h := hD T hT (PiLp.single 2 i x)
  rw [diag_single] at h
  exact congrArg (fun z : HJ => z j) h.symm

omit [Fintype J] in
theorem equivariant_iff (D : HF →L[ℂ] HJ) :
    Equivariant D ↔ ∀ j i, entry D j i ∈ groupVonNeumannAlgebra G := by
  refine ⟨entry_mem D, ?_⟩
  intro h T hT x
  apply PiLp.ext
  intro j
  change D (diag T x) j = T (D x j)
  rw [apply_eq_sum, apply_eq_sum D x, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : entry D j i ∈ (groupVonNeumannAlgebra G : Set Op) := h j i
  rw [groupVonNeumannAlgebra_coe] at hi
  exact DFunLike.congr_fun (hi T hT).symm (x i)

theorem equivariant_iff_inAlgebra (D : HF →L[ℂ] HF) :
    Equivariant D ↔ InAlgebra D := equivariant_iff D

omit [Fintype F] [Fintype J] in
theorem Equivariant.comp {K : Type*}
    {E : HJ →L[ℂ] PiLp 2 (fun _ : K => GroupHilbert G)} {D : HF →L[ℂ] HJ}
    (hE : Equivariant E) (hD : Equivariant D) : Equivariant (E.comp D) := by
  intro T hT x
  rw [comp_apply, comp_apply, hD T hT, hE T hT]

theorem adjoint_equivariant {D : HF →L[ℂ] HJ} (hD : Equivariant D) :
    Equivariant (adjoint D) := by
  intro T hT y
  apply ext_inner_right ℂ
  intro x
  rw [adjoint_inner_left, inner_diag, inner_diag, adjoint_inner_left,
    hD (star T) (star_mem_comm hT)]

omit [Group G] in
theorem block_comp (E : HJ →L[ℂ] HF) (D : HF →L[ℂ] HJ) (i k : F) :
    Blocks.block (E.comp D) i k = ∑ j, entry E i j * entry D j k := by
  classical
  apply ContinuousLinearMap.ext
  intro x
  rw [Blocks.block_apply, comp_apply, apply_eq_sum, ContinuousLinearMap.sum_apply]
  simp only [mul_apply, entry_apply]

theorem trace_comp (E : HJ →L[ℂ] HF) (D : HF →L[ℂ] HJ) :
    tr (E.comp D) = ∑ i, ∑ j, (groupVectorFunctional (entry E i j * entry D j i)).re := by
  simp only [tr, block_comp, ← groupVectorFunctionalCLM_apply, map_sum, Complex.re_sum]

/-- Cyclicity for the two rectangular products. -/
theorem trace_comp_comm (E : HJ →L[ℂ] HF) (D : HF →L[ℂ] HJ)
    (hE : Equivariant E) (hD : Equivariant D) : tr (E.comp D) = tr (D.comp E) := by
  rw [trace_comp, trace_comp, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun i _ => congrArg Complex.re (groupVectorFunctional_tracial
      (entry_mem E hE i j) (entry_mem D hD j i))

theorem trace_eq (D : HF →L[ℂ] HJ) (hD : Equivariant D) :
    tr ((adjoint D).comp D) = tr (D.comp (adjoint D)) :=
  trace_comp_comm _ _ (adjoint_equivariant hD) hD

end Microstates.Rectangular
