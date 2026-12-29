import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.Archimedean.Basic

namespace Microstates.TraceRatio

theorem compare {a b δ s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : b ≤ s)
    (pack : ∀ n : ℕ, n*a < δ → n*b ≤ s) : δ*b ≤ 2*s*a := by
  by_cases hz : b = 0
  · rw [hz] at hs ⊢
    rw [mul_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hs) ha
  have hp := lt_of_le_of_ne hb (Ne.symm hz)
  obtain ⟨n,hn⟩ := exists_nat_gt (s/b)
  have ex : ∃ k : ℕ, s < k*b := ⟨n,(div_lt_iff₀ hp).mp hn⟩
  classical
  let k := Nat.find ex
  have hk : s < k*b := Nat.find_spec ex
  have hk0 : k ≠ 0 := by
    intro h
    rw [h,Nat.cast_zero,zero_mul] at hk
    exact (hb.trans hs).not_gt hk
  have hprev : ((k-1 : ℕ) : ℝ)*b ≤ s := le_of_not_gt
    (Nat.find_min ex (Nat.sub_lt (Nat.pos_of_ne_zero hk0) (by decide)))
  rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hk0),Nat.cast_one] at hprev
  have bound : (k : ℝ)*b ≤ 2*s := by linarith
  have low : δ ≤ k*a := le_of_not_gt (fun h => hk.not_ge (pack k h))
  calc
    δ*b ≤ (k*a)*b := mul_le_mul_of_nonneg_right low hb
    _ = (k*b)*a := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right bound ha

end Microstates.TraceRatio
