import Microstates.PathCoefficient
import Microstates.ExceptionalPaths
import Microstates.RandomDimension
import FreeComplements.Group.RegularCocycle

namespace Microstates.PathBudget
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

open TranslateColumn FreeComplements

open PathCoefficient
variable {J : Type*} [Countable G] [Countable J]
    (a : CutAction.Data G Ω) [IsProbabilityMeasure a.μ]
    (T : I → GroupHilbert G →L[ℂ] PiLp 2 (fun _ : F => GroupHilbert G))
    (S : I → Set Ω)
    (ht : ∀ i g x, T i (rightRegularOperator g x) = diagMap F (rightRegularOperator g) (T i x))
    (hs : ∀ i, MeasurableSet (S i))
    (shape : G → Ω → J) (hm : ∀ g j, MeasurableSet {ω | shape g ω = j})
    (v : J → PiLp 2 (fun _ : F => GroupHilbert G))
    (hv : ∀ j, v j ∈ Submodule.span ℂ (basisSet F G))
include ht hs hm hv

theorem witness (h : (∑' i, a.μ (S i)) < Fintype.card F) :
    ∃ ω, ∃ w : HF, w ≠ 0 ∧
      (∀ i x, a.act x ω ∈ S i → inner ℂ (T i (groupDelta x)) w = 0) ∧
      ∃ good : G → Finset J, ∀ g x, shape g (a.act x ω) ∉ good g →
        evaluate v w (shape g (a.act x ω)) x = 0 := by
  obtain ⟨good,hgood⟩ := ExceptionalPaths.select a.μ shape hm (tsub_pos_of_lt h).ne'
  let B := (g : G) × {j // j ∉ good g}
  choose L hl using fun j => TranslateColumn.realize (hv j)
  let U : I ⊕ B → GroupHilbert G →L[ℂ] HF := Sum.elim T (fun p => L p.2.val)
  let A : I ⊕ B → Set Ω := Sum.elim S (fun p => {ω | shape p.1 ω = p.2.val})
  have hu : ∀ i g x, U i (rightRegularOperator g x) =
      diagMap F (rightRegularOperator g) (U i x) := by
    rintro (i|p)
    · exact ht i
    · exact (hl _).2
  have ha : ∀ i, MeasurableSet (A i) := by
    rintro (i|p)
    · exact hs i
    · exact hm p.1 p.2.val
  have ba : (∑' i, a.μ (A i)) < Fintype.card F := by
    rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
    exact (ENNReal.add_lt_add_left (ne_top_of_lt h) hgood).trans_eq (add_tsub_cancel_of_le h.le)
  obtain ⟨ω,w,hw,he⟩ := RandomDimension.witness a U A hu ha ba
  refine ⟨ω,w,hw,fun i => he (.inl i),good,?_⟩
  intro g x hx
  have e := he (.inr ⟨g,⟨_,hx⟩⟩) x (show shape g (a.act x ω) = shape g (a.act x ω) from rfl)
  rw [evaluate,← at_delta (hl _)]
  exact e

end
end Microstates.PathBudget
