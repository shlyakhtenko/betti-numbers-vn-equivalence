import CStarAbsorption.SpecialPrefixRelations
import Mathlib.Data.List.Count

/-! # Balanced signed words use at most half as many distinct labels -/
namespace CStarAbsorption
variable {I : Type*} [DecidableEq I]

theorem signedDegree_eq_counts (l : List (I × Bool)) (i : I) :
    signedDegree l i = (l.count (i,true) : ℤ) - (l.count (i,false) : ℤ) := by
  induction l with
  | nil => simp [signedDegree_nil]
  | cons a l ih =>
    rcases a with ⟨j,e⟩
    by_cases h : j = i
    · subst j
      cases e <;> simp [signedDegree_cons, signedSign, ih] <;> omega
    · cases e <;> simp [signedDegree_cons, ih, h]

theorem label_count_eq_signed_counts (l : List (I × Bool)) (i : I) :
    (l.map Prod.fst).count i = l.count (i,true) + l.count (i,false) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rcases a with ⟨j,e⟩
    by_cases h : j = i
    · subst j
      cases e <;> simp [ih] <;> omega
    · cases e <;> simp [ih, h]

theorem balanced_signed_counts_equal (l : List (I × Bool)) (i : I)
    (h : signedDegree l i = 0) : l.count (i,true) = l.count (i,false) := by
  rw [signedDegree_eq_counts] at h
  omega

theorem balanced_label_count_ge_two (l : List (I × Bool)) (i : I)
    (hi : i ∈ l.map Prod.fst) (h : signedDegree l i = 0) :
    2 ≤ (l.map Prod.fst).count i := by
  have hp := List.count_pos_iff.mpr hi
  have he := balanced_signed_counts_equal l i h
  rw [label_count_eq_signed_counts] at hp ⊢
  omega

theorem sum_label_counts (l : List (I × Bool)) :
    (∑ i ∈ (l.map Prod.fst).toFinset, (l.map Prod.fst).count i) = l.length := by
  simp

theorem balanced_support_bound (l : List (I × Bool))
    (h : ∀ i, signedDegree l i = 0) : 2 * (l.map Prod.fst).toFinset.card ≤ l.length := by
  calc
    _ = ∑ _i ∈ (l.map Prod.fst).toFinset, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ i ∈ (l.map Prod.fst).toFinset, (l.map Prod.fst).count i := by
      apply Finset.sum_le_sum
      intro i hi
      exact balanced_label_count_ge_two l i (List.mem_toFinset.mp hi) (h i)
    _ = _ := sum_label_counts l

theorem balanced_maximal_support_counts (l : List (I × Bool))
    (h : ∀ i, signedDegree l i = 0)
    (hlen : 2 * (l.map Prod.fst).toFinset.card = l.length)
    (i : I) (hi : i ∈ l.map Prod.fst) :
    l.count (i,true) = 1 ∧ l.count (i,false) = 1 := by
  have hle : ∀ j ∈ (l.map Prod.fst).toFinset, 2 ≤ (l.map Prod.fst).count j :=
    fun j hj => balanced_label_count_ge_two l j (List.mem_toFinset.mp hj) (h j)
  have hs : (∑ _j ∈ (l.map Prod.fst).toFinset, 2) =
      ∑ j ∈ (l.map Prod.fst).toFinset, (l.map Prod.fst).count j := by
    rw [sum_label_counts, ← hlen]
    simp [Nat.mul_comm]
  have hc := (Finset.sum_eq_sum_iff_of_le hle).mp hs i (List.mem_toFinset.mpr hi)
  have he := balanced_signed_counts_equal l i (h i)
  rw [label_count_eq_signed_counts] at hc
  omega

theorem specialPrefix_short_relation_support {ι : Type*}
    (a b : ι) (hab : a ≠ b) (M n p : ℕ) (hM : 1 < M)
    (l : List ((Fin (n + 1) × Bool) × Bool))
    (hzero : ∀ x ∈ l, x.1 ≠ (0, false)) (hlen : l.length < M)
    (hrel : signedWordEval (specialPrefixLetter a b M n) l = 1)
    (hp : l.length ≤ 2 * p) : (l.map Prod.fst).toFinset.card ≤ p := by
  have h := balanced_support_bound l
    (specialPrefix_short_relation_degrees a b hab M n hM l hzero hlen hrel)
  omega

theorem specialPrefix_short_relation_pair_counts {ι : Type*}
    (a b : ι) (hab : a ≠ b) (M n : ℕ) (hM : 1 < M)
    (l : List ((Fin (n + 1) × Bool) × Bool))
    (hzero : ∀ x ∈ l, x.1 ≠ (0, false)) (hlen : l.length < M)
    (hrel : signedWordEval (specialPrefixLetter a b M n) l = 1)
    (hmax : 2 * (l.map Prod.fst).toFinset.card = l.length)
    (i : Fin (n + 1) × Bool) (hi : i ∈ l.map Prod.fst) :
    l.count (i,true) = 1 ∧ l.count (i,false) = 1 := by
  simpa only [List.count_eq_countP, beq_eq_decide] using
    balanced_maximal_support_counts l
      (specialPrefix_short_relation_degrees a b hab M n hM l hzero hlen hrel) hmax i hi

end CStarAbsorption
