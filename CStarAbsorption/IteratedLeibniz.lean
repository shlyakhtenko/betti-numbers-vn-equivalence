import CStarAbsorption.AmbientDerivationSeries
import Mathlib.Data.Nat.Choose.Sum

/-! # Iterated noncommutative Leibniz identities -/
namespace CStarAbsorption
open Finset Nat
variable {A : Type*} [Ring A] [Algebra ℂ A]

theorem derivation_iterate_mul (D : A →ₗ[ℂ] A)
    (hD : ∀ a b, D (a * b) = a * D b + D a * b) (n : ℕ) (a b : A) :
    (D : A → A)^[n] (a * b) =
      ∑ ij ∈ antidiagonal n, n.choose ij.1 •
        ((D : A → A)^[ij.1] a * (D : A → A)^[ij.2] b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul
      (fun i j => (D : A → A)^[i] a * (D : A → A)^[j] b) n]
    simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, hD, smul_add,
      sum_add_distrib, add_right_inj]
    refine sum_congr rfl fun ⟨i, j⟩ hij => ?_
    rw [n.choose_symm_of_eq_add (mem_antidiagonal.mp hij).symm]

theorem derivation_iterate_mul_range (D : A →ₗ[ℂ] A)
    (hD : ∀ a b, D (a * b) = a * D b + D a * b) (n : ℕ) (a b : A) :
    (D : A → A)^[n] (a * b) =
      ∑ i ∈ range (n + 1), n.choose i •
        ((D : A → A)^[i] a * (D : A → A)^[n - i] b) := by
  rw [derivation_iterate_mul D hD]
  exact sum_antidiagonal_eq_sum_range_succ
    (fun i j => n.choose i • ((D : A → A)^[i] a * (D : A → A)^[j] b)) n

theorem exponential_binomial_coefficient (z : ℂ) (i j : ℕ) :
    (z ^ (i + j) / ((i + j).factorial : ℂ)) * ((i + j).choose i : ℂ) =
      (z ^ i / (i.factorial : ℂ)) * (z ^ j / (j.factorial : ℂ)) := by
  have hi : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have hj : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  have hij : ((i + j).factorial : ℂ) ≠ 0 := by exact_mod_cast (i + j).factorial_ne_zero
  have hc : ((i + j).choose i : ℂ) * (i.factorial : ℂ) * (j.factorial : ℂ) =
      ((i + j).factorial : ℂ) := by
    exact_mod_cast (by simpa using
      (Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i j)))
  have hr : ((i + j).choose i : ℂ) / ((i + j).factorial : ℂ) =
      1 / ((i.factorial : ℂ) * (j.factorial : ℂ)) := by
    apply (div_eq_div_iff hij (mul_ne_zero hi hj)).mpr
    simpa only [one_mul, ← mul_assoc] using hc
  calc
    _ = z ^ (i + j) * (((i + j).choose i : ℂ) / ((i + j).factorial : ℂ)) := by ring
    _ = z ^ (i + j) * (1 / ((i.factorial : ℂ) * (j.factorial : ℂ))) := by rw [hr]
    _ = _ := by simp only [pow_add, div_eq_mul_inv, mul_inv_rev]; ring

end CStarAbsorption
