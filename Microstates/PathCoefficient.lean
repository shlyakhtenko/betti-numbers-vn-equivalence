import Microstates.TranslateColumn
import FreeComplements.Group.RegularCocycle

namespace Microstates.PathCoefficient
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
variable {J : Type*} (v : J → PiLp 2 (fun _ : F => GroupHilbert G))
    (hv : ∀ j, v j ∈ Submodule.span ℂ (basisSet F G))
    (w : PiLp 2 (fun _ : F => GroupHilbert G))

def evaluate (j : J) (x : G) :=
  inner ℂ (diagMap F (rightRegularOperator x⁻¹) (v j)) w

include hv in
theorem squareSummable (shape : G → J) (good : Finset J)
    (bad : ∀ x, shape x ∉ good → evaluate v w (shape x) x = 0) :
    ∃ b : GroupHilbert G, ∀ x, b x = evaluate v w (shape x) x := by
  choose T ht using fun j => realize (hv j)
  let u := fun j => mask {x | shape x = j} (adjoint (T j) w)
  refine ⟨∑ j ∈ good, u j,fun x => ?_⟩
  rw [← groupDelta_inner, inner_sum, Finset.sum_eq_single (shape x)]
  · rw [groupDelta_inner]
    simp only [u,mask_apply,Set.indicator_of_mem (show x ∈ {y | shape y = shape x} from rfl)]
    rw [← groupDelta_inner, adjoint_inner_right,at_delta (ht _)]
    rfl
  · intro j _ hj
    simp [groupDelta_inner,u,mask_apply,Ne.symm hj]
  · intro h
    rw [groupDelta_inner]
    simp only [u,mask_apply,Set.indicator_of_mem (show x ∈ {y | shape y = shape x} from rfl)]
    rw [← groupDelta_inner, adjoint_inner_right,at_delta (ht _)]
    exact bad x h

include hv in
theorem regular (shape : G → G → J) (good : G → Finset J)
    (bad : ∀ h x, shape h x ∉ good h → evaluate v w (shape h x) x = 0)
    (f : G → ℂ) (hf : ∀ h x, evaluate v w (shape h x) x = f (h⁻¹*x) - f x) :
    ∃ b : G → GroupHilbert G, IsRegularCocycle b ∧ ∀ h x, b h x = f (h⁻¹*x) - f x := by
  choose b hb using fun h => squareSummable v hv w (shape h) (good h) (bad h)
  have e (h x : G) := (hb h x).trans (hf h x)
  refine ⟨b,?_,e⟩
  intro g h
  apply lp.ext
  funext x
  change b (g*h) x = b g x + leftRegular g (b h) x
  rw [leftRegular_apply,e,e,e,mul_inv_rev,mul_assoc]
  abel

end
end Microstates.PathCoefficient
