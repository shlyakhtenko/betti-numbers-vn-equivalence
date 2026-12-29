import Microstates.ActiveColumns

namespace Microstates.TranslateColumn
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

def Represents (v : HF) (T : GroupHilbert G →L[ℂ] HF) :=
  T (groupDelta 1) = v ∧ ∀ g x, T (rightRegularOperator g x) =
      diagMap F (rightRegularOperator g) (T x)

theorem realize {v : HF} (hv : v ∈ Submodule.span ℂ (basisSet F G)) :
    ∃ T, Represents v T := by
  induction hv using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i,g,rfl⟩ := hu
    refine ⟨(adjoint (PiLp.proj 2 (𝕜 := ℂ) (fun _ : F => GroupHilbert G) i)).comp
      (leftRegularOperator g), ?_, ?_⟩
    · rw [comp_apply,Blocks.adjoint_proj_apply]
      change (PiLp.single 2 i (leftRegular g (groupDelta (1 : G))) : HF) = _
      rw [leftRegular_delta,mul_one]
    · intro h x
      rw [comp_apply,comp_apply,Blocks.adjoint_proj_apply,Blocks.adjoint_proj_apply]
      change _ = Reducing.diag (rightRegularOperator h) _
      rw [Reducing.diag_single]
      exact congrArg (fun z => (PiLp.single 2 i z : HF)) (regular_commute g h x)
  | zero => exact ⟨0,rfl,fun _ _ => (map_zero _).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨T,ht,ct⟩ := hx
    obtain ⟨U,hu,cu⟩ := hy
    exact ⟨T+U,by rw [add_apply,ht,hu],fun g z => by rw [add_apply,add_apply,map_add,ct,cu]⟩
  | smul c x _ hx =>
    obtain ⟨T,ht,ct⟩ := hx
    exact ⟨c • T,by rw [smul_apply,ht],fun g z => by rw [smul_apply,smul_apply,map_smul,ct]⟩

theorem at_delta {v : HF} {T : GroupHilbert G →L[ℂ] HF} (h : Represents v T) (x : G) :
    T (groupDelta x) = diagMap F (rightRegularOperator x⁻¹) v := by
  have e := h.2 x⁻¹ (groupDelta 1)
  rw [h.1] at e
  change T (rightRegular x⁻¹ (groupDelta (1 : G))) = _ at e
  rwa [rightRegular_delta,one_mul,inv_inv] at e

end
end Microstates.TranslateColumn
