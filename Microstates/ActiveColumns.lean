import Microstates.ColumnBudget
import Microstates.ColumnLimit
import Microstates.MatrixLimit

namespace Microstates.ActiveColumns
open Complementation ContinuousLinearMap PartialPolar RangeTrace Rectangular MatrixTrace
  MeasureTheory FieldLimit PolarCovariance
open scoped ENNReal
noncomputable section

variable {G I F Ω : Type*} [Group G] [Fintype I] [Fintype F] [MeasurableSpace Ω]
local notation "HI" => PiLp 2 (fun _ : I => GroupHilbert G)
local notation "HF" => PiLp 2 (fun _ : F => GroupHilbert G)

open ColumnTrace DiagonalCut MatrixLimit
open scoped Classical
variable {ι : Type*} (a : CutAction.Data G Ω)
    (T : ι → GroupHilbert G →L[ℂ] PiLp 2 (fun _ : F => GroupHilbert G))
    (S : ι → Set Ω)
def active (i : ι) (x : G) := a.act x ⁻¹' S i
def column (i : ι) (ω : Ω) :=
  (T i).comp (mask {x | ω ∈ active a S i x})
def synthesis (s : Finset ι) (ω : Ω) :
    PiLp 2 (fun _ : ↥s => GroupHilbert G) →L[ℂ] HF :=
  ∑ i : s, (column a T S i ω).comp (PiLp.proj 2 _ i)

theorem single (s : Finset ι) (ω : Ω) (i : s) (x : G) :
    synthesis a T S s ω (PiLp.single 2 i (groupDelta x)) =
      if ω ∈ active a S i x then T i (groupDelta x) else 0 := by
  rw [synthesis, ContinuousLinearMap.sum_apply, Fintype.sum_eq_single i]
  · by_cases h : ω ∈ active a S i x <;> simp [column,mask_delta,h]
  · intro j hj
    simp [hj]

theorem covariant
    (ht : ∀ i g x, T i (rightRegularOperator g x) = diagMap F (rightRegularOperator g) (T i x))
    (s : Finset ι) : Covariant a (synthesis a T S s) := by
  intro g ω x
  have he (i : s) :
      column a T S i (a.act g ω) (rightRegularOperator g (x i)) =
      diagMap F (rightRegularOperator g) (column a T S i ω (x i)) := by
    rw [column,column,comp_apply,comp_apply,← ht]
    congr 1
    apply lp.ext
    funext k
    change _ = rightRegular g _ k
    rw [rightRegular_apply, mask_apply, mask_apply]
    by_cases h : a.act (k*g) ω ∈ S i <;>
      simp [active, ← a.act_mul, h, rightRegularOperator, rightRegular_apply]
  rw [synthesis,synthesis,ContinuousLinearMap.sum_apply,ContinuousLinearMap.sum_apply,map_sum]
  exact Finset.sum_congr rfl fun i _ => he i

variable [Countable G] (hs : ∀ i, MeasurableSet (S i))
include hs

theorem orbits (s : Finset ι) : Orbits (synthesis a T S s) := by
  intro x
  simp only [synthesis, ContinuousLinearMap.sum_apply, comp_apply]
  exact Finset.stronglyMeasurable_fun_sum _ fun i _ =>
    (T i).continuous.comp_stronglyMeasurable (CutNorm.stronglyMeasurable_mask
      (S := active a S i) (fun k => (a.preserves k).measurable (hs i)) (x i))

theorem adjoints (s : Finset ι) : Orbits (fun ω => adjoint (synthesis a T S s ω)) := by
  have he (A : Set G) : adjoint (mask A) = mask A := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℂ
    intro y
    rw [adjoint_inner_left, mask_inner]
  intro x
  simp only [synthesis, column, map_sum, adjoint_comp, he, ContinuousLinearMap.sum_apply, comp_apply]
  exact Finset.stronglyMeasurable_fun_sum _ fun i _ =>
    (adjoint (PiLp.proj 2 (𝕜 := ℂ) (fun _ : ↥s => GroupHilbert G) i)).continuous.comp_stronglyMeasurable
      (CutNorm.stronglyMeasurable_mask (S := active a S i)
        (fun k => (a.preserves k).measurable (hs i)) (adjoint (T i) x))

end
end Microstates.ActiveColumns
