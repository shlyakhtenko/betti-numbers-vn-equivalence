import CStarAbsorption.SignedWordDegree
import CStarAbsorption.PrefixDegreeBalance

/-! # Short relations among the special prefixes have balanced degrees -/
namespace CStarAbsorption
variable {ι : Type*}

def specialPrefixLetter (a b : ι) (M n : ℕ) (j : Fin (n + 1) × Bool) : FreeGroup ι :=
  if j.2 then specialHalfPrefix a b M j.1 else specialPrefix a b M j.1

theorem specialPrefixLetter_exponent_a (a b : ι) (hab : a ≠ b) (M n : ℕ) (hM : 1 ≤ M)
    (j : Fin (n + 1) × Bool) :
    freeGeneratorExponent a (specialPrefixLetter a b M n j) =
      if j.2 then (M : ℤ) ^ ((j.1 : ℕ) + 1) - 1 else (M : ℤ) ^ (j.1 : ℕ) - 1 := by
  rcases j with ⟨j, e⟩
  cases e <;> simp [specialPrefixLetter, specialHalfPrefix_exponent_a a b hab M j hM,
    specialPrefix_exponent_a a b hab M j hM]

theorem specialPrefixLetter_exponent_b (a b : ι) (hab : a ≠ b) (M n : ℕ) (hM : 1 ≤ M)
    (j : Fin (n + 1) × Bool) :
    freeGeneratorExponent b (specialPrefixLetter a b M n j) = (M : ℤ) ^ (j.1 : ℕ) - 1 := by
  rcases j with ⟨j, e⟩
  cases e <;> simp [specialPrefixLetter, specialHalfPrefix_exponent_b a b hab M j hM,
    specialPrefix_exponent_b a b hab M j hM]

/-- No reduced-word hypothesis is needed; the length bound alone controls signed degrees. -/
theorem specialPrefix_short_relation_degrees (a b : ι) (hab : a ≠ b) (M n : ℕ)
    (hM : 1 < M) (l : List ((Fin (n + 1) × Bool) × Bool))
    (hzero : ∀ x ∈ l, x.1 ≠ (0, false)) (hlen : l.length < M)
    (hrel : signedWordEval (specialPrefixLetter a b M n) l = 1) :
    ∀ j : Fin (n + 1) × Bool, signedDegree l j = 0 := by
  have ht0 : signedDegree l (0, false) = 0 := signedDegree_eq_zero_of_absent l _ hzero
  have hb := signedDegree_total_le_length l
  rw [Fintype.sum_prod_type] at hb
  simp only [Fintype.sum_bool] at hb
  have hsize : (∑ i : Fin (n + 1), (|signedDegree l (i, false)| + |signedDegree l (i, true)|)) < (M : ℤ) := by
    have hl : (l.length : ℤ) < M := by exact_mod_cast hlen
    simpa only [add_comm] using hb.trans_lt hl
  have hfirst := signedWordEval_exponent b (specialPrefixLetter a b M n) l
  rw [hrel] at hfirst
  rw [show freeGeneratorExponent b (1 : FreeGroup ι) = 0 by simp [freeGeneratorExponent, freeWordWeight_one]] at hfirst
  simp_rw [specialPrefixLetter_exponent_b a b hab M n hM.le] at hfirst
  rw [Fintype.sum_prod_type] at hfirst
  simp only [Fintype.sum_bool] at hfirst
  have hsecond := signedWordEval_exponent a (specialPrefixLetter a b M n) l
  rw [hrel] at hsecond
  rw [show freeGeneratorExponent a (1 : FreeGroup ι) = 0 by simp [freeGeneratorExponent, freeWordWeight_one]] at hsecond
  simp_rw [specialPrefixLetter_exponent_a a b hab M n hM.le] at hsecond
  rw [Fintype.sum_prod_type] at hsecond
  simp only [Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true] at hsecond
  obtain ⟨ht, hs⟩ := prefix_degree_balance_fin (M : ℤ) (by exact_mod_cast hM) n
    (fun i => signedDegree l (i, false)) (fun i => signedDegree l (i, true)) ht0 hsize
    (by simpa only [add_mul, add_comm] using hfirst.symm)
    (by simpa only [add_comm] using hsecond.symm)
  rintro ⟨i, e⟩
  cases e with
  | false => exact ht i
  | true => exact hs i

end CStarAbsorption
