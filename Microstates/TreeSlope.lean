import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Microstates.TreeSlope

variable {V : Type*} {R : V → V → Prop} {f : V → ℝ} {C δ : ℝ}

/-- Along the two-ended part of a tree, an almost harmonic function
has almost constant successive differences. -/
theorem propagate (step : ∀ x y, R x y → ∃ z, R y z ∧
    f y - f x ≤ f z - f y + δ) (n : ℕ) (x y : V) (h : R x y) :
    ∃ z, (n : ℝ) * (f y - f x) ≤ f z - f x + (n : ℝ) * (n - 1 : ℝ) * δ / 2 := by
  induction n generalizing x y with
  | zero => exact ⟨x, by simp⟩
  | succ n ih =>
    obtain ⟨z,hz,hd⟩ := step x y h
    obtain ⟨w,hw⟩ := ih y z hz
    refine ⟨w,?_⟩
    push_cast
    linarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) n)]

theorem bound (hb : ∀ x, |f x| ≤ C) (step : ∀ x y, R x y → ∃ z, R y z ∧
    |(f y - f x) - (f z - f y)| ≤ δ) (n : ℕ) {x y : V} (h : R x y) :
    (n : ℝ) * |f y - f x| ≤ 2*C + (n : ℝ) * (n - 1 : ℝ) * δ / 2 := by
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), ← abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), abs_le]
  constructor
  · obtain ⟨z,hz⟩ := propagate (f := fun v => -f v) (δ := δ) (R := R) (by
      intro a b hab
      obtain ⟨c,hc,hd⟩ := step a b hab
      exact ⟨c,hc,by linarith [(abs_le.mp hd).1]⟩) n x y h
    linarith [(abs_le.mp (hb x)).2,(abs_le.mp (hb z)).1]
  · obtain ⟨z,hz⟩ := propagate (f := f) (δ := δ) (R := R) (by
      intro a b hab
      obtain ⟨c,hc,hd⟩ := step a b hab
      exact ⟨c,hc,by linarith [(abs_le.mp hd).2]⟩) n x y h
    linarith [(abs_le.mp (hb x)).1,(abs_le.mp (hb z)).2]

open Filter Topology

theorem flatten {F : ℕ → V → ℝ} {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0))
    (hb : ∀ k x, |F k x| ≤ C) (step : ∀ k x y, R x y → ∃ z, R y z ∧
      |(F k y - F k x) - (F k z - F k y)| ≤ d k) {x y : V} (h : R x y) :
    Tendsto (fun k => F k y - F k x) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨n,hn⟩ := exists_nat_gt (2*C/ε)
  have ht : Tendsto (fun k => 2*C + (n : ℝ) * (n - 1 : ℝ) * d k / 2)
      atTop (𝓝 (2*C)) := by
    simpa using tendsto_const_nhds (x := 2*C) |>.add
      ((tendsto_const_nhds (x := (n : ℝ) * (n - 1 : ℝ)) |>.mul hd).div_const 2)
  filter_upwards [ht.eventually (gt_mem_nhds ((div_lt_iff₀ hε).mp hn))] with k hk
  rw [Real.dist_eq,sub_zero]
  exact lt_of_mul_lt_mul_left ((bound (hb k) (step k) n h).trans_lt hk) (Nat.cast_nonneg n)

end Microstates.TreeSlope
