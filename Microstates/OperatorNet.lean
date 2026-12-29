import Microstates.AsymptoticPacking
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Complex.Basic

namespace Microstates.OperatorNet
open Metric Clouds AsymptoticPacking
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def net (S : Finset H) : Prop :=
  (∀ x ∈ S, ‖x‖ ≤ 1) ∧ ∀ x : H, ‖x‖ = 1 → ∃ y ∈ S, dist x y < 1/4

theorem exists_net [FiniteDimensional ℝ H] :
    ∃ S : Finset H, net S ∧ (S.card : ℝ) ≤ 9 ^ Module.finrank ℝ H := by
  letI : ProperSpace H := FiniteDimensional.proper_real H
  have ht := (isCompact_closedBall (0 : H) 1).totallyBounded
  have hr : (0:ℝ) < 1/8 := by norm_num
  obtain ⟨S,hS,hn⟩ := exists_largest ht hr
  refine ⟨S,⟨fun x hx => ?_, fun x hx => ?_⟩,?_⟩
  · simpa using mem_closedBall.mp (hS.1 hx)
  · obtain ⟨y,hy,hd⟩ := covers ht hr hS hn (y := x) (by simp [hx])
    exact ⟨y,hy,by linarith⟩
  · rw [hn]
    convert packing_upper hr (by norm_num : (0 : ℝ) ≤ 1)
      (Set.Subset.rfl : closedBall (0 : H) 1 ⊆ _) using 2
    norm_num

theorem bound {S : Finset H} (hs : net S) (T : H →L[ℂ] H) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ u ∈ S, ∀ v ∈ S, (inner ℂ (T u) v).re ≤ b) : ‖T‖ ≤ 2*b := by
  have h₀ : ‖T‖ ≤ b + ‖T‖ / 2 := by
    apply ContinuousLinearMap.opNorm_le_of_re_inner_le (by positivity)
    intro x y hx hy
    obtain ⟨u,hu,hxu⟩ := hs.2 x hx
    obtain ⟨v,hv,hyv⟩ := hs.2 y hy
    rw [dist_eq_norm] at hxu hyv
    have aux (a d : H) : (inner ℂ (T a) d).re ≤ ‖T‖ * ‖a‖ * ‖d‖ :=
      (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (T.le_opNorm _) (norm_nonneg _)))
    have ha := aux (x-u) y
    have hd := aux u (y-v)
    rw [map_sub,inner_sub_left,Complex.sub_re,hy,mul_one] at ha
    rw [inner_sub_right,Complex.sub_re] at hd
    have hu' := mul_le_mul_of_nonneg_left (hs.1 u hu) (norm_nonneg T)
    rw [mul_one] at hu'
    change (inner ℂ (T x) y).re ≤ _
    linarith only [ha,hd,h u hu v hv,mul_le_mul_of_nonneg_left hxu.le (norm_nonneg T),
      mul_le_mul hu' hyv.le (norm_nonneg _) (norm_nonneg T)]
  linarith

end Microstates.OperatorNet
