import Microstates.ColumnTrace

namespace Microstates.ColumnBudget
open Complementation ContinuousLinearMap PartialPolar RangeTrace Rectangular MatrixTrace
  MeasureTheory FieldLimit PolarCovariance
open scoped ENNReal
noncomputable section

variable {G I F Ω : Type*} [Group G] [Fintype I] [Fintype F] [MeasurableSpace Ω]
local notation "HI" => PiLp 2 (fun _ : I => GroupHilbert G)
local notation "HF" => PiLp 2 (fun _ : F => GroupHilbert G)

open Blocks ColumnTrace
open scoped Classical

theorem diagonal (D : HI →L[ℂ] HF) (i : I) :
    (groupVectorFunctional (block D.kerᗮ.starProjection i i)).re ≤ 1 := by
  have hp : 0 ≤ 1 - D.kerᗮ.starProjection :=
    sub_nonneg.mpr isStarProjection_starProjection.le_one
  have h := ((ContinuousLinearMap.nonneg_iff_isPositive _).mp hp).conj_adjoint
    (PiLp.proj 2 (fun _ : I => GroupHilbert G) i)
  have ht : 0 ≤ (groupVectorFunctional (block (1 - D.kerᗮ.starProjection) i i)).re :=
    h.re_inner_nonneg_right (groupDelta (1 : G))
  simpa [block_sub, block_one, groupVectorFunctional, inner_sub_right,
    groupDelta_inner,groupDelta_norm] using ht

theorem absent (D : HI →L[ℂ] HF) (i : I)
    (h : D (PiLp.single 2 i (groupDelta (1 : G))) = 0) :
    (groupVectorFunctional (block D.kerᗮ.starProjection i i)).re = 0 := by
  have hz := Submodule.starProjection_orthogonal_apply_eq_zero (K := D.ker)
    (show PiLp.single 2 i (groupDelta (1 : G)) ∈ D.ker from h)
  simp [groupVectorFunctional, block_apply, hz]

theorem budget [Countable G] (a : CutAction.Data G Ω)
    (D : Ω → HI →L[ℂ] HF) (hd : Covariant a D) (hm : Orbits D)
    (ha : Orbits (fun ω => adjoint (D ω)))
    (S : I → Set Ω) (hs : ∀ i, MeasurableSet (S i))
    (hz : ∀ ω i, ω ∉ S i → D ω (PiLp.single 2 i (groupDelta (1 : G))) = 0) :
    (∫⁻ ω, ENNReal.ofReal (tr (D ω).range.topologicalClosure.starProjection) ∂a.μ) ≤
      ∑ i, a.μ (S i) := by
  rw [← trace_eq a D hd hm ha]
  let f := fun i => (S i).indicator (fun _ => (1 : ℝ≥0∞))
  have hf (i) : Measurable (f i) := measurable_const.indicator (hs i)
  calc
    _ ≤ ∫⁻ ω, ∑ i, f i ω ∂a.μ := by
      apply lintegral_mono
      intro ω
      simp only [tr]
      rw [ENNReal.ofReal_sum_of_nonneg]
      · refine Finset.sum_le_sum fun i _ => ?_
        by_cases h : ω ∈ S i
        · simpa [f,h] using ENNReal.ofReal_le_ofReal (diagonal (D ω) i)
        · simp [f,h,absent (D ω) i (hz ω i h)]
      · intro i _
        exact (((ContinuousLinearMap.nonneg_iff_isPositive _).mp
          (show 0 ≤ (D ω).kerᗮ.starProjection from isStarProjection_starProjection.nonneg)).conj_adjoint
          (PiLp.proj 2 (fun _ : I => GroupHilbert G) i)).re_inner_nonneg_right (groupDelta 1)
    _ = _ := by
      rw [lintegral_finsetSum _ (fun i _ => hf i)]
      exact Finset.sum_congr rfl fun i _ => by simp [f, lintegral_indicator_const (hs i)]

end
end Microstates.ColumnBudget
