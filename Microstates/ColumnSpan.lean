import Microstates.ActiveColumns

namespace Microstates.ColumnSpan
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

def space (ω : Ω) (s : Finset ι) :=
  (synthesis a T S s ω).range.topologicalClosure

theorem mem (ω : Ω) (s : Finset ι) (i : ι) (hi : i ∈ s) (x : G)
    (hx : ω ∈ active a S i x) : T i (groupDelta x) ∈ space a T S ω s := by
  apply Submodule.le_topologicalClosure
  exact ⟨PiLp.single 2 (⟨i,hi⟩ : s) (groupDelta x), (single a T S s ω ⟨i,hi⟩ x).trans (if_pos hx)⟩

theorem minimal (ω : Ω) (s : Finset ι) (K : Submodule ℂ HF) (hk : IsClosed (K : Set HF))
    (h : ∀ i ∈ s, ∀ x, ω ∈ active a S i x → T i (groupDelta x) ∈ K) :
    space a T S ω s ≤ K := by
  refine Submodule.topologicalClosure_minimal _ ?_ hk
  rintro _ ⟨y,rfl⟩
  let D := synthesis a T S s ω
  have inc : Submodule.span ℂ (basisSet (↥s) G) ≤ K.comap D.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,g,rfl⟩
    change synthesis a T S s ω (PiLp.single 2 i (groupDelta g)) ∈ K
    rw [ActiveColumns.single]
    split
    · exact h i i.property g (by assumption)
    · exact K.zero_mem
  exact (dense_basis (↥s) G).induction (P := fun z => D z ∈ K)
    (fun _ hz => inc hz) (hk.preimage D.continuous) y

theorem mono (ω : Ω) : Monotone (space a T S ω) := by
  intro s t h
  exact minimal a T S ω s _ (Submodule.isClosed_topologicalClosure _)
    (fun i hi => mem a T S ω t i (h hi))

end
end Microstates.ColumnSpan
