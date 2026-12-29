import Microstates.JumpRates
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The no-jump atom and the marked first-split law, including zero total rate. -/
namespace Microstates.HoldingLaw
open Complementation FreeComplements CocycleRates JumpRates Real MeasureTheory Set
noncomputable section

def survival (r t : ℝ) := exp (-t * r)

theorem append (r q t : ℝ) :
    survival (r + q) t = survival r t * survival q t := by
  simp [survival, mul_add, Real.exp_add]

theorem integral (r t : ℝ) (ht : 0 ≤ t) :
    r * (∫ s in Ioc 0 t, survival r (t - s)) = 1 - survival r t := by
  rw [← MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le ht]
  have hd (s : ℝ) : HasDerivAt (fun x => survival r (t - x))
      (r * survival r (t - s)) s := by
    unfold survival
    convert (((hasDerivAt_id' s).const_sub t).neg.mul_const r).exp using 1
    simp [mul_comm]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    ((show Continuous (fun s => r * survival r (t - s)) by
      unfold survival; fun_prop).intervalIntegrable _ _)]
  simp [survival]

variable {G J : Type*} [Group G] [Fintype J] (c : J → G → GroupHilbert G)

def first (w : List G) (i : Fin w.length) (h : G) (t : ℝ) :=
  rate c w i h * ∫ s in Ioc 0 t, survival (total c w) (t - s)

omit [Group G] in
theorem positive (w : List G) (i : Fin w.length) (h : G) (t : ℝ) :
    0 ≤ first c w i h t :=
  mul_nonneg (row_nonneg c _ _) (integral_nonneg fun _ => (exp_pos _).le)

omit [Group G] in
theorem normalize (w : List G) (t : ℝ) (ht : 0 ≤ t) :
    HasSum (fun h => ∑ i : Fin w.length, first c w i h t)
      (1 - survival (total c w) t) := by
  simp only [first, ← Finset.sum_mul, ← integral (total c w) t ht]
  exact (clocks c w).mul_right _

omit [Group G] in
theorem joint (v w : List G) (t : ℝ) :
    survival (total c (v ++ w)) t =
      survival (total c v) t * survival (total c w) t := by
  rw [total_append, append]

end
end Microstates.HoldingLaw
