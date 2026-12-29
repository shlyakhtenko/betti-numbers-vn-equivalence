import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Refinement of a local real-parameter multiplicative law -/
namespace CStarAbsorption
variable {M : Type*} [Monoid M]

theorem localFlow_nat_mul (β : ℝ → M) (r : ℝ) (hzero : β 0 = 1)
    (hadd : ∀ s t, |s| + |t| < r → β (s + t) = β s * β t)
    (t : ℝ) (n : ℕ) (hn : (n : ℝ) * |t| < r) :
    β ((n : ℝ) * t) = β t ^ n := by
  induction n with
  | zero => simpa using hzero
  | succ n ih =>
    have hn' : (n : ℝ) * |t| < r := by
      push_cast at hn
      nlinarith [abs_nonneg t]
    have hb : |(n : ℝ) * t| + |t| < r := by
      simpa only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n), Nat.cast_add,
        Nat.cast_one, add_mul, one_mul] using hn
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, hadd _ _ hb, ih hn', pow_succ]

theorem localFlow_refinement (β : ℝ → M) (r : ℝ) (hzero : β 0 = 1)
    (hadd : ∀ s t, |s| + |t| < r → β (s + t) = β s * β t)
    (t : ℝ) (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (ht : |t / n| < r) :
    β (t / (n * m : ℕ)) ^ (n * m) = β (t / n) ^ n := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have he : (m : ℝ) * (t / (n * m : ℕ)) = t / n := by
    push_cast
    field_simp
  have hb : (m : ℝ) * |t / (n * m : ℕ)| < r := by
    have h := congrArg abs he
    simp only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ m from Nat.cast_nonneg m)] at h
    rwa [h]
  have hpow := localFlow_nat_mul β r hzero hadd (t / (n * m : ℕ)) m hb
  rw [he] at hpow
  calc
    _ = β (t / (n * m : ℕ)) ^ (m * n) := congrArg
      (fun k : ℕ => β (t / (n * m : ℕ)) ^ k) (Nat.mul_comm n m)
    _ = _ := by rw [pow_mul, ← hpow]

theorem localFlow_subdivision_independent (β : ℝ → M) (r : ℝ) (hzero : β 0 = 1)
    (hadd : ∀ s t, |s| + |t| < r → β (s + t) = β s * β t)
    (t : ℝ) (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (htn : |t / n| < r) (htm : |t / m| < r) :
    β (t / n) ^ n = β (t / m) ^ m := by
  rw [← localFlow_refinement β r hzero hadd t n m hn hm htn,
    ← localFlow_refinement β r hzero hadd t m n hm hn htm, Nat.mul_comm m n]

theorem exists_localFlow_subdivision (r : ℝ) (hr : 0 < r) (t : ℝ) :
    ∃ n : ℕ, 0 < n ∧ |t / n| < r := by
  obtain ⟨n, hn⟩ := exists_nat_gt (|t| / r + 1)
  have hnpos : (0 : ℝ) < n := by
    have hnonneg : 0 ≤ |t| / r := div_nonneg (abs_nonneg t) hr.le
    linarith
  have hn' : 0 < n := by exact_mod_cast hnpos
  refine ⟨n, hn', ?_⟩
  rw [abs_div, abs_of_pos hnpos, div_lt_iff₀ hnpos]
  have h : |t| / r < (n : ℝ) := by linarith
  simpa only [mul_comm] using (div_lt_iff₀ hr).mp h

noncomputable def globalizeLocalFlow (β : ℝ → M) (r : ℝ) (hr : 0 < r) (t : ℝ) : M :=
  let n := (exists_localFlow_subdivision r hr t).choose
  β (t / n) ^ n

theorem globalizeLocalFlow_eq (β : ℝ → M) (r : ℝ) (hr : 0 < r)
    (hzero : β 0 = 1)
    (hadd : ∀ s t, |s| + |t| < r → β (s + t) = β s * β t)
    (t : ℝ) (n : ℕ) (hn : 0 < n) (ht : |t / n| < r) :
    globalizeLocalFlow β r hr t = β (t / n) ^ n :=
  localFlow_subdivision_independent β r hzero hadd t _ n
    (exists_localFlow_subdivision r hr t).choose_spec.1 hn
    (exists_localFlow_subdivision r hr t).choose_spec.2 ht

theorem globalizeLocalFlow_local (β : ℝ → M) (r : ℝ) (hr : 0 < r)
    (hzero : β 0 = 1)
    (hadd : ∀ s t, |s| + |t| < r → β (s + t) = β s * β t)
    (t : ℝ) (ht : |t| < r) : globalizeLocalFlow β r hr t = β t := by
  simpa using globalizeLocalFlow_eq β r hr hzero hadd t 1 (by decide) (by simpa using ht)

theorem globalizeLocalFlow_add (β : ℝ → M) (r : ℝ) (hr : 0 < r)
    (hzero : β 0 = 1)
    (hadd : ∀ s t, |s| + |t| < r → β (s + t) = β s * β t)
    (s t : ℝ) : globalizeLocalFlow β r hr (s + t) =
      globalizeLocalFlow β r hr s * globalizeLocalFlow β r hr t := by
  obtain ⟨n, hn, hb⟩ := exists_localFlow_subdivision r hr (|s| + |t|)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [abs_div, abs_of_pos hnpos,
    abs_of_nonneg (add_nonneg (abs_nonneg s) (abs_nonneg t))] at hb
  have hbound : |s / n| + |t / n| < r := by
    simpa only [abs_div, abs_of_pos hnpos, add_div] using hb
  have hs : |s / n| < r := lt_of_le_of_lt
    (le_add_of_nonneg_right (abs_nonneg (t / n))) hbound
  have ht : |t / n| < r := lt_of_le_of_lt
    (le_add_of_nonneg_left (abs_nonneg (s / n))) hbound
  have hst : |(s + t) / n| < r := by
    rw [add_div]
    exact lt_of_le_of_lt (abs_add_le _ _) hbound
  rw [globalizeLocalFlow_eq β r hr hzero hadd (s + t) n hn hst,
    globalizeLocalFlow_eq β r hr hzero hadd s n hn hs,
    globalizeLocalFlow_eq β r hr hzero hadd t n hn ht, add_div, hadd _ _ hbound]
  have hc : Commute (β (s / n)) (β (t / n)) := by
    show β (s / n) * β (t / n) = β (t / n) * β (s / n)
    rw [← hadd _ _ hbound, ← hadd _ _ (by simpa only [add_comm] using hbound), add_comm]
  exact hc.mul_pow n

theorem globalizeLocalFlow_zero (β : ℝ → M) (r : ℝ) (hr : 0 < r)
    (hzero : β 0 = 1)
    (hadd : ∀ s t, |s| + |t| < r → β (s + t) = β s * β t) :
    globalizeLocalFlow β r hr 0 = 1 := by
  rw [globalizeLocalFlow_local β r hr hzero hadd 0 (by simpa using hr), hzero]

theorem globalizeLocalFlow_neg_mul (β : ℝ → M) (r : ℝ) (hr : 0 < r)
    (hzero : β 0 = 1)
    (hadd : ∀ s t, |s| + |t| < r → β (s + t) = β s * β t) (t : ℝ) :
    globalizeLocalFlow β r hr (-t) * globalizeLocalFlow β r hr t = 1 := by
  rw [← globalizeLocalFlow_add β r hr hzero hadd, neg_add_cancel,
    globalizeLocalFlow_zero β r hr hzero hadd]

theorem globalizeLocalFlow_mul_neg (β : ℝ → M) (r : ℝ) (hr : 0 < r)
    (hzero : β 0 = 1)
    (hadd : ∀ s t, |s| + |t| < r → β (s + t) = β s * β t) (t : ℝ) :
    globalizeLocalFlow β r hr t * globalizeLocalFlow β r hr (-t) = 1 := by
  rw [← globalizeLocalFlow_add β r hr hzero hadd, add_neg_cancel,
    globalizeLocalFlow_zero β r hr hzero hadd]

end CStarAbsorption
