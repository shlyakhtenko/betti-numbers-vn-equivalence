import Microstates.FirstSplit

namespace Microstates.SplitCounts
open Complementation FreeComplements CocycleRates FirstSplit MeasureTheory
open scoped ENNReal
noncomputable section

def conv (a b : ℕ → ℝ≥0∞) (n : ℕ) :=
  ∑ i ∈ Finset.range (n + 1), a i * b (n-i)

theorem triangle (a b : ℕ → ℝ≥0∞) (n : ℕ) :
    ∑ k ∈ Finset.range n, conv a b k ≤
      (∑ i ∈ Finset.range n, a i) * ∑ j ∈ Finset.range n, b j := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    have h (k : ℕ) : conv a b (k+1) =
        conv (fun i => a (i+1)) b k + a 0 * b (k+1) := by
      unfold conv
      rw [Finset.sum_range_succ']
      simp
    rw [Finset.sum_range_succ', Finset.sum_range_succ' a, add_mul,
      Finset.sum_range_succ' b, mul_add (a 0)]
    simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum,
      show conv a b 0 = a 0 * b 0 by simp [conv], add_assoc]
    apply add_le_add_left
    refine (ih _).trans (mul_le_mul_right ?_ _)
    rw [← Finset.sum_range_succ']
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ _))

variable {G J : Type*} [Group G] [Fintype J] (c : J → G → GroupHilbert G)

def prob : ℕ → G → ℝ → ℝ≥0∞
  | 0, g => atom c g
  | n+1, g => step c g fun h s =>
    ∑ i : Fin (n+1), prob i.val h s * prob (n-i.val) (h⁻¹ * g) s
termination_by n _ => n
decreasing_by all_goals omega

theorem succ (n : ℕ) (g : G) :
    prob c (n+1) g = step c g (fun h s =>
      conv (fun i => prob c i h s) (fun i => prob c i (h⁻¹ * g) s) n) := by
  rw [prob]
  simp only [conv, Finset.sum_range]

theorem unique (p : ℕ → G → ℝ → ℝ≥0∞)
    (hz : ∀ g t, 0 ≤ t → p 0 g t = atom c g t)
    (hs : ∀ n g t, 0 ≤ t → p (n+1) g t = step c g (fun h s =>
      conv (fun i => p i h s) (fun i => p i (h⁻¹ * g) s) n) t)
    (n : ℕ) (g : G) (t : ℝ) (ht : 0 ≤ t) : p n g t = prob c n g t := by
  induction n using Nat.strong_induction_on generalizing g t with
  | h n ih =>
    cases n with
    | zero => rw [hz g t ht, prob]
    | succ n =>
      rw [hs n g t ht, succ]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hst
      apply congrArg (_ * ·)
      apply tsum_congr
      intro h
      apply congrArg (_ * ·)
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      exact congrArg₂ (· * ·) (ih i hi' h s hst.1.le) (ih (n-i) (by omega) (h⁻¹ * g) s hst.1.le)

end
end Microstates.SplitCounts
