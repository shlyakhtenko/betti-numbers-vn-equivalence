import Microstates.SplitCounts
import Mathlib.Probability.ProbabilityMassFunction.Basic

/-! The distribution of the number of splits, with the lost mass at infinity. -/
namespace Microstates.SplitDistribution
open Complementation FreeComplements SplitCounts FirstSplit MeasureTheory
open scoped ENNReal
noncomputable section
variable {G J : Type*} [Group G] [Fintype J] [Countable G]
    (c : J → G → GroupHilbert G)

theorem measurable (n : ℕ) (g : G) : Measurable (prob c n g) := by
  induction n using Nat.strong_induction_on generalizing g with
  | h n ih =>
    cases n with
    | zero => rw [prob]; exact measurable_atom c g
    | succ n =>
      rw [prob]
      apply measurable_step
      intro h
      exact Finset.measurable_fun_sum _ fun i _ =>
        (ih i.val (by omega) h).mul (ih (n-i.val) (by omega) (h⁻¹ * g))

theorem finite (n : ℕ) (g : G) (t : ℝ) (ht : 0 ≤ t) :
    ∑ i ∈ Finset.range n, prob c i g t ≤ 1 := by
  induction n generalizing g t with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [SplitCounts.succ, show prob c 0 g = atom c g by rw [prob]]
    refine bound c g t ht n (fun k h s =>
      conv (fun i => prob c i h s) (fun i => prob c i (h⁻¹ * g) s) k) ?_ ?_
    · intro k h
      exact Finset.measurable_fun_sum _ fun i _ =>
        (measurable c i h).mul (measurable c (k-i) (h⁻¹ * g))
    · intro h s hs
      exact (triangle _ _ n).trans ((mul_le_mul' (ih h s hs) (ih (h⁻¹ * g) s hs)).trans
        (by simp))

theorem subprob (g : G) (t : ℝ) (ht : 0 ≤ t) :
    ∑' i, prob c i g t ≤ 1 :=
  ENNReal.tsum_le_of_sum_range_le fun n => finite c n g t ht

def explosion (g : G) (t : ℝ) := 1 - ∑' i, prob c i g t

def law (g : G) (t : ℝ) (ht : 0 ≤ t) : PMF (Option ℕ) :=
  ⟨fun i => Option.elim i (explosion c g t) (fun n => prob c n g t), by
    apply ENNReal.summable.hasSum_iff.mpr
    let e : ℕ ≃ Option ℕ :=
      ⟨(fun | 0 => none | n+1 => some n), (fun | none => 0 | some n => n+1),
        by intro n; cases n <;> rfl, by intro o; cases o <;> rfl⟩
    rw [← e.tsum_eq, tsum_eq_zero_add' ENNReal.summable]
    exact tsub_add_cancel_of_le (subprob c g t ht)⟩

theorem exact_count (g : G) (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    law c g t ht (some n) = prob c n g t := rfl

theorem no_explosion (g : G) (t : ℝ) (ht : 0 ≤ t) :
    law c g t ht none = 0 ↔ ∑' i, prob c i g t = 1 := by
  change 1 - (∑' i, prob c i g t) = 0 ↔ _
  rw [tsub_eq_zero_iff_le]
  exact ⟨fun h => le_antisymm (subprob c g t ht) h, fun h => h.ge⟩

end
end Microstates.SplitDistribution
