import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Interval

/-!
# Two-sided finite-window recurrence uniqueness

The algebraic recurrence argument used in blueprint AZ04. The coefficient maps
may vary with the output index. Only injectivity of the two extreme maps is used;
the actual convolution-coordinate identification is a separate obligation.
-/

namespace FreeComplements
variable {E : Type*} [AddCommGroup E]

theorem recurrence_extreme_zero (C : ℤ → ℤ → E →+ E) (ξ : ℤ → E)
    (a b l j : ℤ) (hj : j ∈ Finset.Icc a b)
    (he : ∑ k ∈ Finset.Icc a b, C l k (ξ (l - k)) = 0)
    (hz : ∀ k ∈ Finset.Icc a b, k ≠ j → ξ (l - k) = 0) :
    C l j (ξ (l - j)) = 0 := by
  have hs : (∑ k ∈ Finset.Icc a b, C l k (ξ (l - k))) = C l j (ξ (l - j)) := by
    apply Finset.sum_eq_single j
    · intro k hk hkj
      rw [hz k hk hkj, map_zero]
    · exact fun hn => (hn hj).elim
  exact hs.symm.trans he

theorem recurrence_nonnegative_zero (C : ℤ → ℤ → E →+ E) (ξ : ℤ → E)
    (a b : ℤ) (hab : a < b)
    (hrec : ∀ l, ∑ j ∈ Finset.Icc a b, C l j (ξ (l - j)) = 0)
    (hinj : ∀ l, Function.Injective (C l a))
    (hwin : ∀ r : ℤ, 0 ≤ r → r < b - a → ξ r = 0) (n : ℕ) : ξ n = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : (n : ℤ) < b - a
    · exact hwin n (by omega) hn
    · have hz : C ((n : ℤ) + a) a (ξ (((n : ℤ) + a) - a)) = 0 := by
        apply recurrence_extreme_zero C ξ a b _ a (Finset.mem_Icc.mpr ⟨le_rfl, le_of_lt hab⟩)
          (hrec _)
        intro j hj hja
        have hj' := Finset.mem_Icc.mp hj
        have hnonneg : 0 ≤ (n : ℤ) + a - j := by omega
        have hlt : ((n : ℤ) + a - j).toNat < n := by omega
        have hi := ih _ hlt
        simpa only [Int.toNat_of_nonneg hnonneg] using hi
      have he := hinj _ (hz.trans (map_zero _).symm)
      simpa only [add_sub_cancel_right] using he

theorem recurrence_negative_zero (C : ℤ → ℤ → E →+ E) (ξ : ℤ → E)
    (a b : ℤ) (hab : a < b)
    (hrec : ∀ l, ∑ j ∈ Finset.Icc a b, C l j (ξ (l - j)) = 0)
    (hinj : ∀ l, Function.Injective (C l b))
    (hpos : ∀ n : ℕ, ξ n = 0) (n : ℕ) : ξ (-(n : ℤ) - 1) = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hz : C (b - (n : ℤ) - 1) b (ξ ((b - (n : ℤ) - 1) - b)) = 0 := by
      apply recurrence_extreme_zero C ξ a b _ b (Finset.mem_Icc.mpr ⟨le_of_lt hab, le_rfl⟩)
        (hrec _)
      intro j hj hjb
      have hj' := Finset.mem_Icc.mp hj
      let r := b - (n : ℤ) - 1 - j
      by_cases hr : 0 ≤ r
      · have hi := hpos r.toNat
        simpa only [Int.toNat_of_nonneg hr] using hi
      · have hm : (-r - 1).toNat < n := by dsimp [r] at *; omega
        have hi := ih _ hm
        have he : -(((-r - 1).toNat : ℕ) : ℤ) - 1 = r := by omega
        rw [he] at hi
        exact hi
    have he := hinj _ (hz.trans (map_zero _).symm)
    have hi : b - (n : ℤ) - 1 - b = -(n : ℤ) - 1 := by omega
    simpa only [hi] using he

theorem recurrence_window_uniqueness (C : ℤ → ℤ → E →+ E) (ξ : ℤ → E)
    (a b : ℤ) (hab : a < b)
    (hrec : ∀ l, ∑ j ∈ Finset.Icc a b, C l j (ξ (l - j)) = 0)
    (ha : ∀ l, Function.Injective (C l a)) (hb : ∀ l, Function.Injective (C l b))
    (hwin : ∀ r : ℤ, 0 ≤ r → r < b - a → ξ r = 0) : ξ = 0 := by
  have hpos := recurrence_nonnegative_zero C ξ a b hab hrec ha hwin
  have hneg := recurrence_negative_zero C ξ a b hab hrec hb hpos
  funext r
  by_cases hr : 0 ≤ r
  · simpa only [Int.toNat_of_nonneg hr] using hpos r.toNat
  · have h := hneg (-r - 1).toNat
    have he : -(((-r - 1).toNat : ℕ) : ℤ) - 1 = r := by omega
    rw [he] at h
    exact h

theorem recurrence_solutions_eq_of_window (C : ℤ → ℤ → E →+ E) (ξ η : ℤ → E)
    (a b : ℤ) (hab : a < b)
    (hξ : ∀ l, ∑ j ∈ Finset.Icc a b, C l j (ξ (l - j)) = 0)
    (hη : ∀ l, ∑ j ∈ Finset.Icc a b, C l j (η (l - j)) = 0)
    (ha : ∀ l, Function.Injective (C l a)) (hb : ∀ l, Function.Injective (C l b))
    (hwin : ∀ r : ℤ, 0 ≤ r → r < b - a → ξ r = η r) : ξ = η := by
  apply sub_eq_zero.mp
  apply recurrence_window_uniqueness C (ξ - η) a b hab
  · intro l
    simp only [Pi.sub_apply, map_sub, Finset.sum_sub_distrib, hξ, hη, sub_self]
  · exact ha
  · exact hb
  · intro r hr hrd
    exact sub_eq_zero.mpr (hwin r hr hrd)

end FreeComplements
