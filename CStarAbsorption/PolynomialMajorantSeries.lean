import CStarAbsorption.PolynomialCoefficientEstimates
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Common-radius summability of the polynomial derivative majorant -/
namespace CStarAbsorption
open Filter
open scoped Topology

noncomputable def polynomialSeriesMajorant (K t : ℝ) (L e j : ℕ) : ℝ :=
  t ^ j / (j.factorial : ℝ) * ∏ i ∈ Finset.range j, (K * (L + i * e : ℕ))

theorem polynomialSeriesMajorant_nonneg (K t : ℝ) (L e j : ℕ)
    (hK : 0 ≤ K) (ht : 0 ≤ t) : 0 ≤ polynomialSeriesMajorant K t L e j := by
  unfold polynomialSeriesMajorant
  positivity

theorem polynomialSeriesMajorant_succ (K t : ℝ) (L e j : ℕ) :
    polynomialSeriesMajorant K t L e (j + 1) =
      (t * K * ((L : ℝ) + (j : ℝ) * e) / (j + 1)) *
        polynomialSeriesMajorant K t L e j := by
  unfold polynomialSeriesMajorant
  rw [Finset.prod_range_succ, pow_succ, Nat.factorial_succ]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, div_eq_mul_inv, mul_inv_rev]
  ring

theorem polynomialSeriesMajorant_factor_tendsto (K t : ℝ) (L e : ℕ) :
    Tendsto (fun j : ℕ => t * K * ((L : ℝ) + (j : ℝ) * e) / (j + 1))
      atTop (𝓝 (t * K * e)) := by
  have h := (tendsto_add_mul_div_add_mul_atTop_nhds (L : ℝ) 1 (e : ℝ)
    (d := 1) one_ne_zero).const_mul (t * K)
  simpa only [one_mul, div_one, mul_div_assoc, mul_comm (e : ℝ), add_comm (1 : ℝ)] using h

theorem polynomialSeriesMajorant_summable (K t : ℝ) (L e : ℕ)
    (hK : 0 ≤ K) (ht : 0 ≤ t) (hr : t * K * e < 1) :
    Summable (polynomialSeriesMajorant K t L e) := by
  obtain ⟨r, hlow, hupp⟩ := exists_between hr
  apply summable_of_ratio_norm_eventually_le hupp
  filter_upwards [(polynomialSeriesMajorant_factor_tendsto K t L e).eventually_le_const hlow]
    with j hj
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (polynomialSeriesMajorant_nonneg K t L e (j + 1) hK ht),
    abs_of_nonneg (polynomialSeriesMajorant_nonneg K t L e j hK ht),
    polynomialSeriesMajorant_succ]
  exact mul_le_mul_of_nonneg_right hj (polynomialSeriesMajorant_nonneg K t L e j hK ht)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem polynomialSeries_term_norm_le (a : ℕ → E) (z : ℂ) (M K : ℝ) (L e j : ℕ)
    (ha : ‖a j‖ ≤ M * ∏ i ∈ Finset.range j, (K * (L + i * e : ℕ))) :
    ‖(z ^ j / (j.factorial : ℂ)) • a j‖ ≤
      M * polynomialSeriesMajorant K ‖z‖ L e j := by
  simp only [norm_smul, norm_div, norm_pow, Complex.norm_natCast]
  calc
    _ ≤ (‖z‖ ^ j / (j.factorial : ℝ)) *
        (M * ∏ i ∈ Finset.range j, (K * (L + i * e : ℕ))) :=
      mul_le_mul_of_nonneg_left ha (by positivity)
    _ = M * polynomialSeriesMajorant K ‖z‖ L e j := by
      unfold polynomialSeriesMajorant
      ring

theorem polynomialSeries_norm_summable (a : ℕ → E) (z : ℂ) (M K : ℝ) (L e : ℕ)
    (hK : 0 ≤ K) (hr : ‖z‖ * K * e < 1)
    (ha : ∀ j, ‖a j‖ ≤ M * ∏ i ∈ Finset.range j, (K * (L + i * e : ℕ))) :
    Summable (fun j => ‖(z ^ j / (j.factorial : ℂ)) • a j‖) := by
  apply Summable.of_nonneg_of_le (fun j => norm_nonneg _)
    (fun j => polynomialSeries_term_norm_le a z M K L e j (ha j))
  exact (polynomialSeriesMajorant_summable K ‖z‖ L e hK (norm_nonneg _) hr).mul_left M

theorem polynomialSeries_summable [CompleteSpace E] (a : ℕ → E) (z : ℂ)
    (M K : ℝ) (L e : ℕ) (hK : 0 ≤ K) (hr : ‖z‖ * K * e < 1)
    (ha : ∀ j, ‖a j‖ ≤ M * ∏ i ∈ Finset.range j, (K * (L + i * e : ℕ))) :
    Summable (fun j => (z ^ j / (j.factorial : ℂ)) • a j) :=
  (polynomialSeries_norm_summable a z M K L e hK hr ha).of_norm

variable {I A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℂ A]

theorem polynomialDerivation_normSeries_summable (x : I → A) (D : A →ₗ[ℂ] A)
    (hD : ∀ a b, D (a * b) = a * D b + D a * b)
    (Q : I → List (ℂ × List I)) (hEval : ∀ i, formalPolynomialValue x (Q i) = D (x i))
    (p : List (ℂ × List I)) (R K : ℝ) (L e : ℕ) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hx : ∀ i, ‖x i‖ ≤ R)
    (hQ : ∀ i, polynomialPresentationWeight (Q i) R ≤ K * R)
    (hdeg : ∀ i t, t ∈ Q i → t.2.length ≤ e + 1)
    (hp : ∀ t ∈ p, t.2.length ≤ L) (z : ℂ) (hz : ‖z‖ * K * e < 1) :
    Summable (fun j => ‖(z ^ j / (j.factorial : ℂ)) •
      (D : A → A)^[j] (formalPolynomialValue x p)‖) :=
  polynomialSeries_norm_summable _ z (polynomialPresentationWeight p R) K L e hK hz
    (polynomialDerivation_iterate_norm_le x D hD Q hEval p R K L e hR hK hx hQ hdeg hp)

end CStarAbsorption
