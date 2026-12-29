import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Complex.BigOperators
import Mathlib.Algebra.Star.Module

/-!
# Tracial squares of an operator-valued Gram matrix

For a factorization B = Yᴴ Y, replace each column yᵢ of Y by the matrix yᵢ yᵢᴴ.
The real trace pairing of these matrices gives Re τ(Bᵢⱼ* Bᵢⱼ) by cyclicity.
Only finite principal submatrices are needed, even for an infinite index set.
-/

namespace Microstates.GramTrace

open scoped Matrix

variable {A G I J : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
  {τ : A →ₗ[ℂ] ℂ}

/-- Entry of the matrix formed from the i-th column and its adjoint. -/
def columnSquare (Y : Matrix J I A) (i : I) (p : J × J) : A :=
  Y p.2 i * star (Y p.1 i)

/-- The trace pairing of the two column squares is the required kernel entry. -/
theorem entry_eq [Fintype J] (htr : ∀ a b, τ (a * b) = τ (b * a))
    (Y : Matrix J I A) (i j : I) :
    (τ (star ((Yᴴ * Y) i j) * (Yᴴ * Y) i j)).re =
      ∑ p : J × J, (τ (star (columnSquare Y i p) * columnSquare Y j p)).re := by
  rw [Fintype.sum_prod_type, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, star_sum, star_mul, star_star,
    Finset.sum_mul, Finset.mul_sum, map_sum, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [columnSquare, star_mul, star_star, mul_assoc]
  rw [htr (star (Y k j)), mul_assoc, mul_assoc]

omit [Algebra ℂ A] in
/-- Local star-square factorizations force Hermitian symmetry on the whole matrix. -/
theorem hermitian (B : Matrix G G A)
    (hB : ∀ s : Finset G, ∃ Y : Matrix s s A,
      B.submatrix Subtype.val Subtype.val = Yᴴ * Y) : B.IsHermitian := by
  classical
  apply Matrix.ext
  intro g h
  let s : Finset G := {g, h}
  obtain ⟨Y, hY⟩ := hB s
  have hs : (B.submatrix (fun i : s => i.val) (fun i : s => i.val)).IsHermitian := by
    rw [hY]
    exact Matrix.isHermitian_conjTranspose_mul_self Y
  exact hs.apply ⟨g, by simp [s]⟩ ⟨h, by simp [s]⟩

variable [StarModule ℂ A]

private theorem quadratic_nonneg [Fintype I] (hpos : ∀ a, 0 ≤ (τ (star a * a)).re)
    (z : I → A) (c : I → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * (τ (star (z i) * z j)).re * c j := by
  have hp := hpos (∑ i, (c i : ℂ) • z i)
  simp only [star_sum, star_smul, Complex.star_def, Complex.conj_ofReal, Finset.sum_mul,
    Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul, smul_eq_mul,
    Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero] at hp
  rw [Finset.sum_comm] at hp
  convert hp using 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- The finite sum is a sum of nonnegative traces, one per matrix entry. -/
theorem finite_nonneg [Fintype I] [Fintype J]
    (htr : ∀ a b, τ (a * b) = τ (b * a)) (hpos : ∀ a, 0 ≤ (τ (star a * a)).re)
    (Y : Matrix J I A) (c : I → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * (τ (star ((Yᴴ * Y) i j) * (Yᴴ * Y) i j)).re * c j := by
  simp only [entry_eq htr, Finset.mul_sum, Finset.sum_mul]
  have h := Finset.sum_nonneg (s := Finset.univ) (fun p _ =>
    quadratic_nonneg hpos (fun i => columnSquare Y i p) c)
  rw [Finset.sum_comm] at h
  convert h using 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- Tracial squared norms of the entries of a locally positive operator kernel
form a positive semidefinite real matrix on the original index set. -/
theorem posSemidef (htr : ∀ a b, τ (a * b) = τ (b * a))
    (hpos : ∀ a, 0 ≤ (τ (star a * a)).re) (B : Matrix G G A)
    (hB : ∀ s : Finset G, ∃ Y : Matrix s s A,
      B.submatrix Subtype.val Subtype.val = Yᴴ * Y) :
    (Matrix.of fun g h => (τ (star (B g h) * B g h)).re).PosSemidef := by
  constructor
  · apply Matrix.ext
    intro g h
    have hb := hermitian B hB
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, hb.apply]
    rw [htr]
  intro c
  obtain ⟨Y, hY⟩ := hB c.support
  have hp := finite_nonneg htr hpos Y (fun i => c i.val)
  rw [← hY] at hp
  simp only [Finsupp.sum, Matrix.of_apply, star_trivial]
  rw [← Finset.sum_coe_sort c.support]
  convert hp using 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_coe_sort c.support]
  rfl

end Microstates.GramTrace
