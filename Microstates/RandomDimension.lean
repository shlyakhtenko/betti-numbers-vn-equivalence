import Microstates.ColumnSpan

namespace Microstates.RandomDimension
open ColumnSpan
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
variable {ι : Type*} (a : CutAction.Data G Ω)
    (T : ι → GroupHilbert G →L[ℂ] PiLp 2 (fun _ : F => GroupHilbert G))
    (S : ι → Set Ω)

def K (ω : Ω) := (⨆ s, space a T S ω s).topologicalClosure

local instance spaceProjection (ω : Ω) (s : Finset ι) :
    (space a T S ω s).HasOrthogonalProjection := by
  unfold space
  infer_instance
local instance KProjection (ω : Ω) : (K a T S ω).HasOrthogonalProjection := by
  unfold K
  infer_instance
set_option maxHeartbeats 1200000
variable [Countable G] [Countable ι]
    (ht : ∀ i g x, T i (rightRegularOperator g x) = diagMap F (rightRegularOperator g) (T i x))
    (hs : ∀ i, MeasurableSet (S i))
include ht hs

theorem expected :
    (∫⁻ ω, ENNReal.ofReal (tr (K a T S ω).starProjection) ∂a.μ) ≤ ∑' i, a.μ (S i) := by
  refine ColumnLimit.budget a.μ (space a T S) (mono a T S)
    (fun s => CutLoss.measurable_tr ((orbits a T S hs s).closedRange (adjoints a T S hs s)))
    (fun i => a.μ (S i)) ?_
  intro s
  have b := ColumnBudget.budget a (synthesis a T S s) (covariant a T S ht s)
    (orbits a T S hs s) (adjoints a T S hs s) (fun i => S i) (fun i => hs i)
    (by
      intro ω i hi
      have hz : ω ∉ active a S i 1 := by
        simpa only [active, Set.mem_preimage, a.act_one] using hi
      have e := (ActiveColumns.single a T S s ω i 1).trans (if_neg hz)
      convert! e using 1
      exact congrArg (synthesis a T S s ω) (by
        apply PiLp.ext
        intro j
        by_cases hj : j = i <;> simp [hj]))
  exact b.trans_eq (Finset.sum_attach s (fun i => a.μ (S i)))

theorem witness [IsProbabilityMeasure a.μ] (h : (∑' i, a.μ (S i)) < Fintype.card F) :
    ∃ ω, ∃ w : HF, w ≠ 0 ∧ ∀ i x, a.act x ω ∈ S i → inner ℂ (T i (groupDelta x)) w = 0 := by
  have hn : ∃ ω, K a T S ω ≠ ⊤ := by
    by_contra! hall
    have b := (expected a T S ht hs).trans_lt h
    have he (ω : Ω) : (K a T S ω).starProjection = 1 := by
      ext1 x
      exact Submodule.starProjection_eq_self_iff.mpr (by rw [hall]; trivial)
    simp [he] at b
  obtain ⟨ω,hω⟩ := hn
  have hk : (K a T S ω)ᗮ ≠ ⊥ := mt Submodule.orthogonal_eq_bot_iff.mp hω
  obtain ⟨w,hw,hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  refine ⟨ω,w,hw0,fun i x hx => hw _ ?_⟩
  apply Submodule.le_topologicalClosure
  exact (le_iSup (space a T S ω) {i}) (ColumnSpan.mem a T S ω {i} i (by simp) x hx)

end
end Microstates.RandomDimension
