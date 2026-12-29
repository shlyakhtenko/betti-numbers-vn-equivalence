import FreeComplements.Group.FoxCoefficients
import FreeComplements.Group.FoxCosets
import FreeComplements.Operator.FoxDisplacement
import FreeComplements.Operator.CoefficientAverage
namespace FreeComplements
open Complementation
variable {I : Type*} [DecidableEq I]

/-- The signed inverse endpoint translation contributed by one Fox occurrence. -/
noncomputable def foxSignedVector (L : List (I × Bool)) (i : Fin L.length)
    (ξ : GroupHilbert (FreeGroup I)) : GroupHilbert (FreeGroup I) :=
  if L[i.val].2 then leftRegular (foxEndpoint L i)⁻¹ ξ
  else -leftRegular (foxEndpoint L i)⁻¹ ξ

omit [DecidableEq I] in
/-- Each signed endpoint translation preserves the vector norm. -/
theorem foxSignedVector_norm (L : List (I × Bool)) (i : Fin L.length)
    (ξ : GroupHilbert (FreeGroup I)) : ‖foxSignedVector L i ξ‖ = ‖ξ‖ := by
  unfold foxSignedVector
  split <;> simp only [norm_neg, LinearIsometryEquiv.norm_map]

/-- The evaluated derivative adjoint is the exact signed endpoint sum. -/
theorem foxDerivative_adjoint_eq_sum_letters (j : I) (L : List (I × Bool))
    (ξ : GroupHilbert (FreeGroup I)) :
    (groupRingRegular (foxDerivative j (FreeGroup.mk L))).adjoint ξ =
      ∑ i : Fin L.length, if L[i.val].1 = j then foxSignedVector L i ξ else 0 := by
  rw [foxDerivative_eq_sum_letters, map_sum, map_sum, ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  unfold foxLetterTerm foxSignedVector
  split
  · split <;> simp_all only [map_neg, groupRingRegular_of, leftRegularOperator_adjoint,
      ContinuousLinearMap.neg_apply] <;> rfl
  · simp_all
variable [Fintype I]
/-- Embed a signed endpoint vector in its actual generator coordinate. -/
noncomputable def foxLetterVector (L : List (I × Bool)) (i : Fin L.length)
    (ξ : GroupHilbert (FreeGroup I)) : PiLp 2 (fun _ : I => GroupHilbert (FreeGroup I)) :=
  PiLp.single 2 L[i.val].1 (foxSignedVector L i ξ)

/-- Each embedded letter vector has the original vector norm. -/
theorem foxLetterVector_norm (L : List (I × Bool)) (i : Fin L.length)
    (ξ : GroupHilbert (FreeGroup I)) : ‖foxLetterVector L i ξ‖ = ‖ξ‖ := by
  simp only [foxLetterVector, PiLp.norm_single, foxSignedVector_norm]

/-- The actual Fox-row adjoint is the finite sum over letter occurrences. -/
theorem foxRow_adjoint_eq_sum_letters (L : List (I × Bool))
    (ξ : GroupHilbert (FreeGroup I)) :
    (foxRow (FreeGroup.mk L)).adjoint ξ = ∑ i : Fin L.length, foxLetterVector L i ξ := by
  apply PiLp.ext
  intro j
  rw [foxRow_adjoint_apply, foxDerivative_adjoint_eq_sum_letters]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, foxLetterVector, PiLp.single_apply, eq_comm]
/-- Exact double-sum expansion of the squared Fox-row adjoint norm. -/
theorem foxRow_adjoint_norm_sq_expansion (L : List (I × Bool))
    (ξ : GroupHilbert (FreeGroup I)) :
    ‖(foxRow (FreeGroup.mk L)).adjoint ξ‖ ^ 2 =
      ∑ i : Fin L.length, ∑ j : Fin L.length,
        (inner ℂ (foxLetterVector L i ξ) (foxLetterVector L j ξ)).re := by
  rw [foxRow_adjoint_eq_sum_letters, norm_sq_eq_re_inner (𝕜 := ℂ), sum_inner]
  simp only [inner_sum, map_sum]
  rfl
/-- Different generator coordinates are orthogonal. -/
theorem foxLetterVector_inner (L : List (I × Bool)) (i j : Fin L.length)
    (ξ : GroupHilbert (FreeGroup I)) :
    inner ℂ (foxLetterVector L i ξ) (foxLetterVector L j ξ) =
      if L[i.val].1 = L[j.val].1 then
        inner ℂ (foxSignedVector L i ξ) (foxSignedVector L j ξ) else 0 := by
  simp only [foxLetterVector, PiLp.inner_apply]
  rw [Finset.sum_eq_single L[i.val].1]
  · by_cases he : L[i.val].1 = L[j.val].1 <;> simp [he]
  · intro b hb hbi
    simp [PiLp.single_apply, hbi]
  · simp
omit [DecidableEq I] [Fintype I] in
/-- The signed pair norm is the coefficient norm of the ordered endpoint product. -/
theorem foxSignedVector_inner_norm (L : List (I × Bool)) (i j : Fin L.length)
    (ξ : GroupHilbert (FreeGroup I)) :
    ‖inner ℂ (foxSignedVector L i ξ) (foxSignedVector L j ξ)‖ =
      ‖inner ℂ ξ (leftRegular (foxEndpoint L i * (foxEndpoint L j)⁻¹) ξ)‖ := by
  have he := (leftRegular (foxEndpoint L i)).inner_map_map
    (leftRegular (foxEndpoint L i)⁻¹ ξ) (leftRegular (foxEndpoint L j)⁻¹ ξ)
  simp only [← leftRegular_mul, mul_inv_cancel, leftRegular_one] at he
  unfold foxSignedVector
  split <;> split
  all_goals try simp only [inner_neg_left, inner_neg_right, norm_neg]
  all_goals exact congrArg norm he.symm
/-- The diagonal contribution is word length times the squared vector norm. -/
theorem foxLetterVector_diagonal_sum (L : List (I × Bool))
    (ξ : GroupHilbert (FreeGroup I)) :
    (∑ i : Fin L.length, (inner ℂ (foxLetterVector L i ξ) (foxLetterVector L i ξ)).re) =
      L.length * ‖ξ‖ ^ 2 := by
  have hi (i : Fin L.length) :
      (inner ℂ (foxLetterVector L i ξ) (foxLetterVector L i ξ)).re = ‖ξ‖ ^ 2 := by
    change RCLike.re (inner ℂ (foxLetterVector L i ξ) (foxLetterVector L i ξ)) = _
    rw [← norm_sq_eq_re_inner, foxLetterVector_norm]
  simp only [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Concrete off-diagonal control from G05, G06 and G07. -/
theorem foxLetterVector_offDiagonal_bound (L : List (I × Bool))
    (hL : FreeGroup.IsCyclicallyReduced L) (hg : RootFree (FreeGroup.mk L))
    {ξ : GroupHilbert (FreeGroup I)} (hξ : ‖ξ‖ = 1)
    (i j : Fin L.length) (hne : i ≠ j) {N : ℕ} (hN : 0 < N) :
    ‖inner ℂ (foxLetterVector L i ξ) (foxLetterVector L j ξ)‖ ≤
      2 / Real.sqrt N + (N + 1) *
        (2 * Real.sqrt (Fintype.card I) * ‖(foxRow (FreeGroup.mk L)).adjoint ξ‖) := by
  rw [foxLetterVector_inner]
  split
  · rename_i hgen
    rw [foxSignedVector_inner_norm]
    have h := free_coefficient_approx_fixed_le hg
      (foxEndpoint_mul_inv_not_mem_zpowers L hL i j hgen hne) hξ hN
    exact h.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (fox_fundamental_displacement_le (FreeGroup.mk L) ξ)
        (show 0 ≤ (N : ℝ) + 1 by positivity)))
  · simp only [norm_zero]
    positivity
end FreeComplements
