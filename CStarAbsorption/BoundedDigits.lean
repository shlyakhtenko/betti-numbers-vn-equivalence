import Mathlib.Tactic

/-! # Uniqueness of bounded integer digits in a positive base -/
namespace CStarAbsorption

theorem boundedDigit_head (M a b : ℤ) (hM : 0 < M) (ha : |a| < M)
    (he : a + M * b = 0) : a = 0 ∧ b = 0 := by
  have hab := abs_lt.mp ha
  have hb : b = 0 := by
    by_contra hb
    have hc : b ≤ -1 ∨ 1 ≤ b := by omega
    rcases hc with hc | hc <;> nlinarith
  exact ⟨by simpa [hb] using he, hb⟩

theorem digitSum_split (M : ℤ) (a : ℕ → ℤ) (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), a i * M ^ i) =
      a 0 + M * ∑ i ∈ Finset.range n, a (i + 1) * M ^ i := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, mul_one]
  have he : (∑ i ∈ Finset.range n, a (i + 1) * M ^ (i + 1)) =
      ∑ i ∈ Finset.range n, M * (a (i + 1) * M ^ i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [pow_succ]
    ring
  rw [he, add_comm]

/-- Signed coefficients of magnitude less than the base cannot cancel to zero. -/
theorem bounded_digits_zero (M : ℤ) (hM : 0 < M) (n : ℕ) (a : ℕ → ℤ)
    (ha : ∀ i, i < n → |a i| < M)
    (he : ∑ i ∈ Finset.range n, a i * M ^ i = 0) :
    ∀ i, i < n → a i = 0 := by
  induction n generalizing a with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [digitSum_split] at he
    obtain ⟨h0, ht⟩ := boundedDigit_head M (a 0)
      (∑ i ∈ Finset.range n, a (i + 1) * M ^ i) hM (ha 0 (by omega)) he
    have htail := ih (fun i => a (i + 1)) (fun i hi => ha (i + 1) (by omega)) ht
    intro i hi
    cases i with
    | zero => exact h0
    | succ i => exact htail i (by omega)

/-- The missing constant digit is controlled by the bound on the coefficient sum. -/
theorem bounded_shifted_digits_zero (M : ℤ) (hM : 0 < M) (n : ℕ) (a : ℕ → ℤ)
    (h0 : a 0 = 0) (ha : ∀ i, i < n → |a i| < M)
    (hsum : |∑ i ∈ Finset.range n, a i| < M)
    (he : ∑ i ∈ Finset.range n, a i * (M ^ i - 1) = 0) :
    ∀ i, i < n → a i = 0 := by
  cases n with
  | zero => intro i hi; omega
  | succ n =>
    simp_rw [mul_sub, mul_one] at he
    rw [Finset.sum_sub_distrib, digitSum_split, h0, zero_add] at he
    obtain ⟨_, ht⟩ := boundedDigit_head M (-(∑ i ∈ Finset.range (n + 1), a i))
      (∑ i ∈ Finset.range n, a (i + 1) * M ^ i) hM (by simpa using hsum) (by linarith)
    have htail := bounded_digits_zero M hM n (fun i => a (i + 1))
      (fun i hi => ha (i + 1) (by omega)) ht
    intro i hi
    cases i with
    | zero => exact h0
    | succ i => exact htail i (by omega)

end CStarAbsorption
