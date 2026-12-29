import Microstates.LogTail
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Microstates.FisherCut
open MeasureTheory Set Real Filter LogTail
open scoped Topology
noncomputable section

def level (u : ℝ) := exp (-u / 4)

theorem pos (u : ℝ) : 0 < level u := exp_pos _

theorem integrable (T : ℝ) : IntegrableOn level (Ioc 0 T) :=
  (show Continuous level by unfold level; fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem integral {T : ℝ} (ht : 0 ≤ T) :
    (∫ u in Ioc 0 T, level u) = 4 * (1 - level T) := by
  rw [← intervalIntegral.integral_of_le ht]
  have h (u : ℝ) : HasDerivAt (fun x => -4 * level x) (level u) u := by
    unfold level
    convert (((hasDerivAt_id' u).neg.div_const 4).exp.const_mul (-4)) using 1
    simp only [Pi.neg_apply]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    ((show Continuous level by unfold level; fun_prop).intervalIntegrable _ _)]
  simp [level]
  ring

variable {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup D] [NormedSpace ℂ D]

theorem projection (Q : E →L[ℂ] D) (P : E →L[ℂ] E)
    (hp : ∀ v, ‖P v‖ ≤ ‖v‖) {u : ℝ}
    (hcut : ∀ v, level u * ‖P v‖ ≤ ‖Q v‖)
    (z S : E) {K : ℝ} (he : ‖Q (z - S)‖ ≤ K * level u ^ 2) :
    ‖P S‖^2 ≤ ‖z‖^2 + 2 * ‖S‖ * K * level u := by
  have hd := (hcut (z-S)).trans he
  rw [map_sub] at hd
  have hb : ‖P z - P S‖ ≤ K * level u := by
    apply le_of_mul_le_mul_left _ (pos u)
    exact hd.trans_eq (by ring)
  have ha : ‖P S‖ - ‖z‖ ≤ K * level u := by
    rw [norm_sub_rev] at hb
    exact (sub_le_sub_left (hp z) _).trans ((norm_sub_norm_le _ _).trans hb)
  have hk := (norm_nonneg _).trans hb
  have h := mul_le_mul_of_nonneg_left ha (norm_nonneg (P S))
  have h' := mul_le_mul_of_nonneg_right (hp S) hk
  nlinarith [sq_nonneg (‖P S‖ - ‖z‖)]

end
end Microstates.FisherCut
