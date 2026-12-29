import CStarAbsorption.FreeWordWeight

/-! # Signed-word evaluation, degrees, and the total degree bound -/
namespace CStarAbsorption
variable {I ι G : Type*}

def signedSign (e : Bool) : ℤ := if e then 1 else -1

theorem signedSign_abs (e : Bool) : |signedSign e| = 1 := by cases e <;> norm_num [signedSign]

def signedWordEval [Group G] (z : I → G) : List (I × Bool) → G
  | [] => 1
  | (i, e) :: l => (if e then z i else (z i)⁻¹) * signedWordEval z l

noncomputable def signedDegree (l : List (I × Bool)) (i : I) : ℤ := by
  classical
  exact (l.map (fun a => if a.1 = i then signedSign a.2 else 0)).sum

theorem signedDegree_nil (i : I) : signedDegree [] i = 0 := by simp [signedDegree]

theorem signedDegree_cons [DecidableEq I] (a : I × Bool) (l : List (I × Bool)) (i : I) :
    signedDegree (a :: l) i = (if a.1 = i then signedSign a.2 else 0) + signedDegree l i := by
  classical
  simp [signedDegree]

theorem signedDegree_eq_zero_of_absent (l : List (I × Bool)) (i : I)
    (hi : ∀ a ∈ l, a.1 ≠ i) : signedDegree l i = 0 := by
  classical
  induction l with
  | nil => exact signedDegree_nil i
  | cons a l ih =>
    rw [signedDegree_cons, if_neg (hi a (by simp)), zero_add]
    exact ih (fun b hb => hi b (by simp [hb]))

theorem signedDegree_total_le_length [Fintype I] (l : List (I × Bool)) :
    (∑ i : I, |signedDegree l i|) ≤ (l.length : ℤ) := by
  classical
  induction l with
  | nil => simp [signedDegree_nil]
  | cons a l ih =>
    have hb : (∑ i : I, |signedDegree (a :: l) i|) ≤
        (∑ i : I, |if a.1 = i then signedSign a.2 else 0|) +
        ∑ i : I, |signedDegree l i| := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i hi
      rw [signedDegree_cons]
      exact abs_add_le _ _
    have he : (∑ i : I, |if a.1 = i then signedSign a.2 else 0|) = 1 := by
      simp [apply_ite, signedSign_abs]
    rw [he] at hb
    simpa only [List.length_cons, Nat.cast_add, Nat.cast_one] using hb.trans (by linarith)

theorem signedWordEval_weight [Fintype I] (w : ι → ℤ) (z : I → FreeGroup ι)
    (l : List (I × Bool)) :
    freeWordWeight w (signedWordEval z l) = ∑ i : I, signedDegree l i * freeWordWeight w (z i) := by
  classical
  induction l with
  | nil => simp [signedWordEval, freeWordWeight_one, signedDegree_nil]
  | cons a l ih =>
    rw [signedWordEval, freeWordWeight_mul, ih]
    simp_rw [signedDegree_cons, add_mul]
    rw [Finset.sum_add_distrib]
    have he : (∑ i : I, (if a.1 = i then signedSign a.2 else 0) * freeWordWeight w (z i)) =
        signedSign a.2 * freeWordWeight w (z a.1) := by simp [ite_mul]
    rw [he]
    cases a with
    | mk i e => cases e <;> simp [signedSign, freeWordWeight_inv]

theorem signedWordEval_exponent [Fintype I] (i : ι) (z : I → FreeGroup ι)
    (l : List (I × Bool)) :
    freeGeneratorExponent i (signedWordEval z l) =
      ∑ j : I, signedDegree l j * freeGeneratorExponent i (z j) := by
  classical
  exact signedWordEval_weight (fun j => if j = i then 1 else 0) z l

end CStarAbsorption
