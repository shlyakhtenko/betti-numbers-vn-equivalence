import Microstates.RandomDimension
import Microstates.TranslateColumn

namespace Microstates.RandomSpan
open ActiveColumns
open Complementation ContinuousLinearMap PartialPolar RangeTrace Rectangular MatrixTrace
  MeasureTheory FieldLimit PolarCovariance
open scoped ENNReal
noncomputable section

variable {G I F Ω : Type*} [Group G] [Fintype I] [Fintype F] [MeasurableSpace Ω]
local notation "HI" => PiLp 2 (fun _ : I => GroupHilbert G)
local notation "HF" => PiLp 2 (fun _ : F => GroupHilbert G)

open ColumnTrace DiagonalCut MatrixLimit
open scoped Classical

open TranslateColumn
attribute [local instance] RandomDimension.KProjection
variable {ι : Type*} (a : CutAction.Data G Ω)
    (v : ι → PiLp 2 (fun _ : F => GroupHilbert G)) (S : ι → Set Ω)

def generators (ω : Ω) : Set HF :=
  {u | ∃ i x, a.act x ω ∈ S i ∧ u = diagMap F (rightRegularOperator x⁻¹) (v i)}

theorem span_eq (T : ι → GroupHilbert G →L[ℂ] HF) (ht : ∀ i, Represents (v i) (T i)) (ω : Ω) :
    RandomDimension.K a T S ω = (Submodule.span ℂ (generators a v S ω)).topologicalClosure := by
  apply le_antisymm
  · apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_topologicalClosure _)
    apply iSup_le
    intro s
    apply ColumnSpan.minimal _ _ _ _ _ _ (Submodule.isClosed_topologicalClosure _)
    intro i _ x hx
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i,x,hx,at_delta (ht i) x⟩)
  · apply Submodule.topologicalClosure_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨i,x,hx,rfl⟩
    rw [← at_delta (ht i)]
    exact (le_iSup (ColumnSpan.space a T S ω) {i}) (ColumnSpan.mem a T S ω {i} i (by simp) x hx)

variable [Countable G] [Countable ι]
    (hv : ∀ i, v i ∈ Submodule.span ℂ (basisSet F G))
    (hs : ∀ i, MeasurableSet (S i))
include hv hs

theorem expected :
    (∫⁻ ω, ENNReal.ofReal (tr (Submodule.span ℂ (generators a v S ω)).topologicalClosure.starProjection)
      ∂a.μ) ≤ ∑' i, a.μ (S i) := by
  choose T ht using fun i => realize (hv i)
  refine (le_of_eq ?_).trans (RandomDimension.expected a T S (fun i => (ht i).2) hs)
  apply lintegral_congr
  intro ω
  have h := span_eq a v S T ht ω
  congr 2
  exact le_antisymm (Submodule.starProjection_le_starProjection_iff.mpr h.ge)
    (Submodule.starProjection_le_starProjection_iff.mpr h.le)

theorem witness [IsProbabilityMeasure a.μ] (h : (∑' i, a.μ (S i)) < Fintype.card F) :
    ∃ ω, ∃ w : HF, w ≠ 0 ∧ ∀ i x, a.act x ω ∈ S i →
      inner ℂ (diagMap F (rightRegularOperator x⁻¹) (v i)) w = 0 := by
  choose T ht using fun i => realize (hv i)
  simp_rw [← fun i => at_delta (ht i)]
  exact RandomDimension.witness a T S (fun i => (ht i).2) hs h

end
end Microstates.RandomSpan
