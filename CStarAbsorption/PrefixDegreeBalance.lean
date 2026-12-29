import CStarAbsorption.BoundedDigits

/-! # The two integer equations force zero signed degrees for special prefixes -/
namespace CStarAbsorption

theorem prefix_degree_balance (M : ℤ) (hM : 1 < M) (n : ℕ) (t s : ℕ → ℤ)
    (ht0 : t 0 = 0)
    (hsize : (∑ i ∈ Finset.range n, (|t i| + |s i|)) < M)
    (hfirst : ∑ i ∈ Finset.range n, (t i + s i) * (M ^ i - 1) = 0)
    (hsecond : ∑ i ∈ Finset.range n,
      (t i * (M ^ i - 1) + s i * (M ^ (i + 1) - 1)) = 0) :
    (∀ i, i < n → t i = 0) ∧ (∀ i, i < n → s i = 0) := by
  have hbound (i : ℕ) (hi : i < n) : |t i| + |s i| < M :=
    (Finset.single_le_sum (fun j _ => add_nonneg (abs_nonneg (t j)) (abs_nonneg (s j)))
      (Finset.mem_range.mpr hi)).trans_lt hsize
  have hdiff : (M - 1) * (∑ i ∈ Finset.range n, s i * M ^ i) = 0 := by
    have he : (M - 1) * (∑ i ∈ Finset.range n, s i * M ^ i) =
        (∑ i ∈ Finset.range n, (t i * (M ^ i - 1) + s i * (M ^ (i + 1) - 1))) -
        (∑ i ∈ Finset.range n, (t i + s i) * (M ^ i - 1)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [pow_succ]
      ring
    rw [he, hsecond, hfirst, sub_self]
  have hs0 : ∑ i ∈ Finset.range n, s i * M ^ i = 0 :=
    (mul_eq_zero.mp hdiff).resolve_left (by omega)
  have hsz := bounded_digits_zero M (by omega) n s
    (fun i hi => by have hb := hbound i hi; have ht := abs_nonneg (t i); omega) hs0
  have hsumt : |∑ i ∈ Finset.range n, t i| < M := by
    apply lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _) (lt_of_le_of_lt _ hsize)
    exact Finset.sum_le_sum (fun i _ => le_add_of_nonneg_right (abs_nonneg (s i)))
  have htEq : ∑ i ∈ Finset.range n, t i * (M ^ i - 1) = 0 := by
    convert hfirst using 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [hsz i (Finset.mem_range.mp hi), add_zero]
  exact ⟨bounded_shifted_digits_zero M (by omega) n t ht0
    (fun i hi => by have hb := hbound i hi; have hs := abs_nonneg (s i); omega) hsumt htEq, hsz⟩

theorem prefix_degree_balance_fin (M : ℤ) (hM : 1 < M) (n : ℕ)
    (t s : Fin (n + 1) → ℤ) (ht0 : t 0 = 0)
    (hsize : (∑ i, (|t i| + |s i|)) < M)
    (hfirst : ∑ i, (t i + s i) * (M ^ (i : ℕ) - 1) = 0)
    (hsecond : ∑ i,
      (t i * (M ^ (i : ℕ) - 1) + s i * (M ^ ((i : ℕ) + 1) - 1)) = 0) :
    (∀ i, t i = 0) ∧ (∀ i, s i = 0) := by
  let t' : ℕ → ℤ := fun i => if hi : i < n + 1 then t ⟨i, hi⟩ else 0
  let s' : ℕ → ℤ := fun i => if hi : i < n + 1 then s ⟨i, hi⟩ else 0
  have hte (i : Fin (n + 1)) : t' i = t i := dif_pos i.isLt
  have hse (i : Fin (n + 1)) : s' i = s i := dif_pos i.isLt
  have hsize' : (∑ i ∈ Finset.range (n + 1), (|t' i| + |s' i|)) < M := by
    rw [← Fin.sum_univ_eq_sum_range]
    simpa only [hte, hse] using hsize
  have hfirst' : ∑ i ∈ Finset.range (n + 1), (t' i + s' i) * (M ^ i - 1) = 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    simpa only [hte, hse] using hfirst
  have hsecond' : ∑ i ∈ Finset.range (n + 1),
      (t' i * (M ^ i - 1) + s' i * (M ^ (i + 1) - 1)) = 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    simpa only [hte, hse] using hsecond
  obtain ⟨ht, hs⟩ := prefix_degree_balance M hM (n + 1) t' s'
    (by simpa [t'] using ht0) hsize' hfirst' hsecond'
  exact ⟨fun i => by simpa only [hte] using ht i i.isLt,
    fun i => by simpa only [hse] using hs i i.isLt⟩

end CStarAbsorption
