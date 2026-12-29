import FreeComplements.Operator.MonotoneLimits

/-! # Exact scalar cutoff functions and inequalities from F02 -/

namespace FreeComplements

noncomputable def closedCutoffScalar (j : ℕ) (t x : ℝ) : ℝ :=
  max 0 (1 - (j : ℝ) * max (x - t) 0)

theorem closedCutoffScalar_continuous (j : ℕ) (t : ℝ) :
    Continuous (closedCutoffScalar j t) := by
  unfold closedCutoffScalar
  fun_prop

theorem closedCutoffScalar_nonneg (j : ℕ) (t x : ℝ) : 0 ≤ closedCutoffScalar j t x :=
  le_max_left _ _

theorem closedCutoffScalar_le_one (j : ℕ) (t x : ℝ) : closedCutoffScalar j t x ≤ 1 := by
  unfold closedCutoffScalar
  exact max_le (by norm_num) (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)))

theorem closedCutoffScalar_antitone (t x : ℝ) : Antitone (fun j => closedCutoffScalar j t x) := by
  intro i j hij
  exact max_le_max_left _ (sub_le_sub_left
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (le_max_right _ _)) _)

theorem closedCutoffScalar_eq_one (j : ℕ) {t x : ℝ} (h : x ≤ t) :
    closedCutoffScalar j t x = 1 := by
  simp [closedCutoffScalar, max_eq_right (sub_nonpos.mpr h)]

theorem closedCutoffScalar_double_le_sq (j : ℕ) (t x : ℝ) :
    closedCutoffScalar (2 * j) t x ≤ closedCutoffScalar j t x ^ 2 := by
  let u : ℝ := (j : ℝ) * max (x - t) 0
  have hu : 0 ≤ u := mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)
  change max 0 (1 - (↑(2 * j) : ℝ) * max (x - t) 0) ≤ (max 0 (1 - u)) ^ 2
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
  change max 0 (1 - 2 * u) ≤ (max 0 (1 - u)) ^ 2
  by_cases h : 0 ≤ 1 - 2 * u
  · rw [max_eq_right h, max_eq_right (by linarith : 0 ≤ 1 - u)]
    nlinarith [sq_nonneg u]
  · rw [max_eq_left (le_of_not_ge h)]
    exact sq_nonneg _

theorem closedCutoffScalar_defect (j : ℕ) (t x : ℝ) :
    0 ≤ closedCutoffScalar j t x - closedCutoffScalar j t x ^ 2 ∧
      closedCutoffScalar j t x - closedCutoffScalar j t x ^ 2 ≤
        closedCutoffScalar j t x - closedCutoffScalar (2 * j) t x := by
  constructor
  · nlinarith [closedCutoffScalar_nonneg j t x, closedCutoffScalar_le_one j t x]
  · exact sub_le_sub_left (closedCutoffScalar_double_le_sq j t x) _

theorem closedCutoffScalar_eq_zero {j : ℕ} (hj : 0 < j) {t x : ℝ}
    (hx : t + 1 / (j : ℝ) ≤ x) : closedCutoffScalar j t x = 0 := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hd : 1 / (j : ℝ) ≤ x - t := by linarith
  have hxt : 0 ≤ x - t := (by positivity : (0 : ℝ) ≤ 1 / j).trans hd
  have hm := (div_le_iff₀ hj').mp hd
  rw [closedCutoffScalar, max_eq_left hxt]
  exact max_eq_left (by nlinarith)

theorem closedCutoffScalar_threshold_mono (j : ℕ) (x : ℝ) :
    Monotone (fun t => closedCutoffScalar j t x) := by
  intro s t hst
  exact max_le_max_left _ (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (max_le_max_right _ (sub_le_sub_left hst x))
      (Nat.cast_nonneg j)) _)

theorem closedCutoffScalar_mul_upper {j : ℕ} (hj : 0 < j) (t x : ℝ) :
    x * closedCutoffScalar j t x ≤ (t + 1 / (j : ℝ)) * closedCutoffScalar j t x := by
  by_cases hx : x ≤ t + 1 / (j : ℝ)
  · exact mul_le_mul_of_nonneg_right hx (closedCutoffScalar_nonneg j t x)
  · rw [closedCutoffScalar_eq_zero hj (le_of_not_ge hx), mul_zero, mul_zero]

theorem closedCutoffScalar_complement_lower (j : ℕ) {t x : ℝ}
    (ht : 0 ≤ t) (hx : 0 ≤ x) : t * (1 - closedCutoffScalar j t x) ≤ x := by
  by_cases hxt : x ≤ t
  · rw [closedCutoffScalar_eq_one j hxt, sub_self, mul_zero]
    exact hx
  · have hf := closedCutoffScalar_nonneg j t x
    nlinarith

end FreeComplements
