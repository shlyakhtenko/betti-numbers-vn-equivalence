import FreeComplements.Operator.FoxExpansion
namespace FreeComplements
open Complementation

/-- A diagonal-one row has at most N-1 off-diagonal errors. -/
theorem sum_matrix_row_lower_bound {N : ℕ} (hN : 0 < N) (f : Fin N → Fin N → ℝ)
    (B : ℝ) (hd : ∀ i, f i i = 1) (ho : ∀ i j, i ≠ j → -B ≤ f i j) (i : Fin N) :
    1 - ((N : ℝ) - 1) * B ≤ ∑ j, f i j := by
  have hs := Finset.sum_le_sum (s := Finset.univ.erase i)
    (fun j hj => ho i j (Ne.symm (Finset.ne_of_mem_erase hj)))
  simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ N),
    Nat.cast_one] at hs
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), hd]
  linarith
/-- The exact ordered-pair error bound for a diagonal-one finite matrix. -/
theorem sum_matrix_lower_bound {N : ℕ} (hN : 0 < N) (f : Fin N → Fin N → ℝ)
    (B : ℝ) (hd : ∀ i, f i i = 1) (ho : ∀ i j, i ≠ j → -B ≤ f i j) :
    (N : ℝ) - N * (N - 1) * B ≤ ∑ i, ∑ j, f i j := by
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => sum_matrix_row_lower_bound hN f B hd ho i)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_sub, mul_one, ← mul_assoc] using hs
/-- The source minimum constant is a lower bound forced by the quadratic inequality. -/
theorem quadratic_gap_lower {ell C s : ℝ} (hell : 0 < ell) (hC : 0 ≤ C) (hs : 0 ≤ s)
    (h : ell / 2 ≤ s ^ 2 + C * s) :
    min (Real.sqrt ell / 2) (ell / (4 * (C + 1))) ≤ s := by
  by_contra hn
  have hlt := lt_of_not_ge hn
  have h1 := lt_of_lt_of_le hlt (min_le_left _ _)
  have h2 := lt_of_lt_of_le hlt (min_le_right _ _)
  have hden : 0 < 4 * (C + 1) := by positivity
  have hmul := (lt_div_iff₀ hden).mp h2
  have hsq : s ^ 2 < ell / 4 := by
    nlinarith [Real.sq_sqrt hell.le, Real.sqrt_nonneg ell]
  nlinarith

/-- The source averaging parameter N=16*ell^2. -/
def foxGapSampleSize (ell : ℕ) : ℕ := 16 * ell ^ 2

/-- The source coefficient C=2*sqrt(n)*ell*(ell-1)*(N+1). -/
noncomputable def foxGapLinearConstant (n ell : ℕ) : ℝ :=
  2 * Real.sqrt n * ((ell : ℝ) * (ell - 1)) * (foxGapSampleSize ell + 1)

/-- The exact positive-gap constant prescribed in blueprint G08. -/
noncomputable def cyclicFoxGap (n ell : ℕ) : ℝ :=
  min (Real.sqrt ell / 2) ((ell : ℝ) / (4 * (foxGapLinearConstant n ell + 1)))

/-- The square root of the source sample size is exactly four times the word length. -/
theorem foxGapSampleSize_sqrt (ell : ℕ) : Real.sqrt (foxGapSampleSize ell) = 4 * ell := by
  simp only [foxGapSampleSize, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16), Real.sqrt_sq (Nat.cast_nonneg ell)]
  norm_num

/-- The source linear coefficient is nonnegative for nonempty words. -/
theorem foxGapLinearConstant_nonneg (n ell : ℕ) (hell : 0 < ell) :
    0 ≤ foxGapLinearConstant n ell := by
  have h : (1 : ℝ) ≤ ell := by exact_mod_cast hell
  unfold foxGapLinearConstant
  positivity

/-- The source gap constant is strictly positive for nonempty words. -/
theorem cyclicFoxGap_pos (n ell : ℕ) (hell : 0 < ell) : 0 < cyclicFoxGap n ell := by
  have h := foxGapLinearConstant_nonneg n ell hell
  unfold cyclicFoxGap
  positivity

/-- Exact normalization of the constant off-diagonal error term. -/
theorem foxGap_sample_error (ell : ℕ) (hell : 0 < ell) :
    ((ell : ℝ) * (ell - 1)) * (2 / Real.sqrt (foxGapSampleSize ell)) = (ell - 1) / 2 := by
  rw [foxGapSampleSize_sqrt]
  have hn : (ell : ℝ) ≠ 0 := by positivity
  field_simp
  ring

variable {I : Type*} [DecidableEq I] [Fintype I]
/-- The actual squared Fox-row norm lower bound after counting all ordered pairs. -/
theorem foxRow_adjoint_unit_lower_bound (L : List (I × Bool))
    (hL : FreeGroup.IsCyclicallyReduced L) (hg : RootFree (FreeGroup.mk L))
    {ξ : GroupHilbert (FreeGroup I)} (hξ : ‖ξ‖ = 1) {N : ℕ} (hN : 0 < N) :
    (L.length : ℝ) - L.length * (L.length - 1) *
      (2 / Real.sqrt N + (N + 1) *
        (2 * Real.sqrt (Fintype.card I) * ‖(foxRow (FreeGroup.mk L)).adjoint ξ‖)) ≤
      ‖(foxRow (FreeGroup.mk L)).adjoint ξ‖ ^ 2 := by
  have hp : 0 < L.length := by
    by_contra hh
    have hz : L = [] := by simpa using Nat.eq_zero_of_not_pos hh
    apply hg.1
    simp only [hz, ← FreeGroup.one_eq_mk]
  rw [foxRow_adjoint_norm_sq_expansion]
  apply sum_matrix_lower_bound hp
  · intro i
    change RCLike.re (inner ℂ (foxLetterVector L i ξ) (foxLetterVector L i ξ)) = _
    rw [← norm_sq_eq_re_inner, foxLetterVector_norm, hξ, one_pow]
  · intro i j hij
    exact (abs_le.mp ((Complex.abs_re_le_norm _).trans
      (foxLetterVector_offDiagonal_bound L hL hg hξ i j hij hN))).1
/-- The prescribed sample size gives the source quadratic lower bound. -/
theorem foxRow_adjoint_unit_quadratic (L : List (I × Bool))
    (hL : FreeGroup.IsCyclicallyReduced L) (hg : RootFree (FreeGroup.mk L))
    {ξ : GroupHilbert (FreeGroup I)} (hξ : ‖ξ‖ = 1) :
    (L.length : ℝ) / 2 ≤ ‖(foxRow (FreeGroup.mk L)).adjoint ξ‖ ^ 2 +
      foxGapLinearConstant (Fintype.card I) L.length * ‖(foxRow (FreeGroup.mk L)).adjoint ξ‖ := by
  have hp : 0 < L.length := by
    by_contra hh
    have hz : L = [] := by simpa using Nat.eq_zero_of_not_pos hh
    apply hg.1
    simp only [hz, ← FreeGroup.one_eq_mk]
  have hN : 0 < foxGapSampleSize L.length := by unfold foxGapSampleSize; positivity
  have h := foxRow_adjoint_unit_lower_bound L hL hg hξ hN
  rw [mul_add, foxGap_sample_error L.length hp] at h
  unfold foxGapLinearConstant
  nlinarith only [h]
/-- The prescribed gap bound for unit vectors. -/
theorem foxRow_adjoint_unit_gap (L : List (I × Bool))
    (hL : FreeGroup.IsCyclicallyReduced L) (hg : RootFree (FreeGroup.mk L))
    {ξ : GroupHilbert (FreeGroup I)} (hξ : ‖ξ‖ = 1) :
    cyclicFoxGap (Fintype.card I) L.length ≤ ‖(foxRow (FreeGroup.mk L)).adjoint ξ‖ := by
  have hp : 0 < L.length := by
    by_contra hh
    have hz : L = [] := by simpa using Nat.eq_zero_of_not_pos hh
    apply hg.1
    simp only [hz, ← FreeGroup.one_eq_mk]
  exact quadratic_gap_lower (by exact_mod_cast hp)
    (foxGapLinearConstant_nonneg _ _ hp) (norm_nonneg _)
    (foxRow_adjoint_unit_quadratic L hL hg hξ)

/-- The prescribed gap bound for every vector, including zero. -/
theorem foxRow_adjoint_gap (L : List (I × Bool))
    (hL : FreeGroup.IsCyclicallyReduced L) (hg : RootFree (FreeGroup.mk L))
    (ξ : GroupHilbert (FreeGroup I)) :
    cyclicFoxGap (Fintype.card I) L.length * ‖ξ‖ ≤ ‖(foxRow (FreeGroup.mk L)).adjoint ξ‖ := by
  by_cases hξ : ξ = 0
  · simp [hξ]
  have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  let η := (‖ξ‖ : ℂ)⁻¹ • ξ
  have hη : ‖η‖ = 1 := by
    simp only [η, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      inv_mul_cancel₀ (ne_of_gt hn)]
  have hb := foxRow_adjoint_unit_gap L hL hg hη
  simp only [η, map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm] at hb
  exact (le_div_iff₀ hn).mp (by simpa only [div_eq_mul_inv, mul_comm] using hb)
omit [DecidableEq I] [Fintype I] in
/-- Full G08: positivity and the exact homogeneous Fox-row gap for a cyclically reduced nonpower. -/
theorem freeGroup_cyclic_fox_gap {n : ℕ} {g : FreeGroup (Fin n)}
    (hg : RootFree g) (hcyc : FreeGroup.IsCyclicallyReduced g.toWord) :
    0 < cyclicFoxGap n (FreeGroup.norm g) ∧
      ∀ ξ : GroupHilbert (FreeGroup (Fin n)),
        cyclicFoxGap n (FreeGroup.norm g) * ‖ξ‖ ≤ ‖(foxRow g).adjoint ξ‖ := by
  have hp : 0 < g.toWord.length := by
    by_contra hh
    have hz : g.toWord = [] := by simpa using Nat.eq_zero_of_not_pos hh
    apply hg.1
    rw [← FreeGroup.mk_toWord (x := g), hz, ← FreeGroup.one_eq_mk]
  constructor
  · exact cyclicFoxGap_pos n _ hp
  · intro ξ
    simpa only [FreeGroup.mk_toWord, Fintype.card_fin, FreeGroup.norm] using
      foxRow_adjoint_gap g.toWord hcyc (by simpa only [FreeGroup.mk_toWord] using hg) ξ
end FreeComplements
