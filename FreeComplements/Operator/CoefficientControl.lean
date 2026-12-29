import FreeComplements.Operator.ConjugateAverage
namespace FreeComplements
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Unit-vector matrix coefficients of a contraction vary by at most twice the vector distance. -/
theorem contraction_coefficient_sub_le (A : H →L[ℂ] H) (hA : ‖A‖ ≤ 1)
    {ξ η : H} (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) :
    ‖inner ℂ ξ (A ξ) - inner ℂ η (A η)‖ ≤ 2 * ‖ξ - η‖ := by
  have he : inner ℂ ξ (A ξ) - inner ℂ η (A η) =
      inner ℂ (ξ - η) (A ξ) + inner ℂ η (A (ξ - η)) := by
    simp only [map_sub, inner_sub_left, inner_sub_right]
    ring
  rw [he]
  have hb (v : H) : ‖A v‖ ≤ ‖v‖ := (A.le_opNorm v).trans (by nlinarith [norm_nonneg v])
  calc
    _ ≤ ‖inner ℂ (ξ - η) (A ξ)‖ + ‖inner ℂ η (A (ξ - η))‖ := norm_add_le _ _
    _ ≤ ‖ξ - η‖ * ‖A ξ‖ + ‖η‖ * ‖A (ξ - η)‖ :=
      add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ ≤ _ := by
      nlinarith [hb ξ, hb (ξ - η), norm_nonneg (ξ - η)]
open Complementation
/-- Forward and inverse regular translations have equal displacement at a vector. -/
theorem regular_inverse_displacement {G : Type*} [Group G] (g : G) (ξ : GroupHilbert G) :
    ‖leftRegular g⁻¹ ξ - ξ‖ = ‖leftRegular g ξ - ξ‖ := by
  calc
    _ = ‖leftRegular g (leftRegular g⁻¹ ξ - ξ)‖ := ((leftRegular g).norm_map _).symm
    _ = _ := by
      simp only [map_sub, ← leftRegular_mul, mul_inv_cancel, leftRegular_one, norm_sub_rev]
/-- Telescoping bounds the displacement of a natural power by its exponent. -/
theorem regular_pow_displacement_le {G : Type*} [Group G] (g : G)
    (ξ : GroupHilbert G) (n : ℕ) :
    ‖leftRegular (g ^ n) ξ - ξ‖ ≤ n * ‖leftRegular g ξ - ξ‖ := by
  induction n with
  | zero => simp only [pow_zero, leftRegular_one, sub_self, norm_zero, Nat.cast_zero, zero_mul, le_refl]
  | succ n ih =>
    calc
      _ ≤ ‖leftRegular (g ^ (n + 1)) ξ - leftRegular g ξ‖ + ‖leftRegular g ξ - ξ‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖leftRegular (g ^ n) ξ - ξ‖ + ‖leftRegular g ξ - ξ‖ := by
        rw [pow_succ', leftRegular_mul, ← map_sub, (leftRegular g).norm_map]
      _ ≤ _ := by
        simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm] using
          add_le_add_right ih ‖leftRegular g ξ - ξ‖
/-- The same displacement estimate holds for negative integer powers. -/
theorem regular_inverse_pow_displacement_le {G : Type*} [Group G] (g : G)
    (ξ : GroupHilbert G) (n : ℕ) :
    ‖leftRegular (g ^ (-(n : ℤ))) ξ - ξ‖ ≤ n * ‖leftRegular g ξ - ξ‖ := by
  simpa only [zpow_neg, zpow_natCast, inv_pow, regular_inverse_displacement] using
    regular_pow_displacement_le g⁻¹ ξ n
/-- Conjugated matrix coefficients equal coefficients at the inverse-translated vector. -/
theorem regular_conjugate_coefficient {G : Type*} [Group G] (h x : G)
    (ξ : GroupHilbert G) :
    inner ℂ ξ (leftRegular (h * x * h⁻¹) ξ) =
      inner ℂ (leftRegular h⁻¹ ξ) (leftRegular x (leftRegular h⁻¹ ξ)) := by
  have he := (leftRegular h).inner_map_map (leftRegular h⁻¹ ξ)
    (leftRegular x (leftRegular h⁻¹ ξ))
  simpa only [← leftRegular_mul, mul_inv_cancel, leftRegular_one, mul_assoc] using he
/-- A single conjugate changes a unit-vector coefficient by at most twice its exponent times the displacement. -/
theorem regular_conjugate_coefficient_sub_le {G : Type*} [Group G] (g x : G)
    {ξ : GroupHilbert G} (hξ : ‖ξ‖ = 1) (n : ℕ) :
    ‖inner ℂ ξ (leftRegular (g ^ n * x * (g ^ n)⁻¹) ξ) -
      inner ℂ ξ (leftRegular x ξ)‖ ≤ 2 * (n * ‖leftRegular g ξ - ξ‖) := by
  rw [regular_conjugate_coefficient]
  have hA : ‖leftRegularOperator x‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    exact le_of_eq (by simpa only [one_mul] using (leftRegular x).norm_map v)
  have hc := contraction_coefficient_sub_le (leftRegularOperator x) hA
    (ξ := leftRegular (g ^ n)⁻¹ ξ) (by rw [(leftRegular (g ^ n)⁻¹).norm_map, hξ]) hξ
  exact hc.trans (mul_le_mul_of_nonneg_left
    (by simpa only [zpow_neg, zpow_natCast] using regular_inverse_pow_displacement_le g ξ n)
    (by norm_num))
end FreeComplements
