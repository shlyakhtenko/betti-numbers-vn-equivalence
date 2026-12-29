import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
namespace FreeComplements
variable {A : Type*} [NormedRing A] [StarRing A] [CStarRing A]

omit [CStarRing A] in
/-- The square of a finite sum has only diagonal terms when mixed star products vanish. -/
theorem star_sum_mul_sum_eq_diagonal {J : Type*} (s : Finset J) (T : J → A)
    (hT : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → star (T i) * T j = 0) :
    star (∑ i ∈ s, T i) * (∑ i ∈ s, T i) = ∑ i ∈ s, star (T i) * T i := by
  classical
  rw [star_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  exact Finset.sum_eq_single i (fun j hj hji => hT i hi j hj hji.symm)
    (fun h => (h hi).elim)

/-- The squared norm of a star-orthogonal sum is bounded by the sum of squared norms. -/
theorem orthogonal_sum_norm_sq_le {J : Type*} (s : Finset J) (T : J → A)
    (hT : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → star (T i) * T j = 0) :
    ‖∑ i ∈ s, T i‖ ^ 2 ≤ ∑ i ∈ s, ‖T i‖ ^ 2 := by
  rw [sq, ← CStarRing.norm_star_mul_self, star_sum_mul_sum_eq_diagonal s T hT]
  simpa only [CStarRing.norm_star_mul_self, ← sq] using
    norm_sum_le s (fun i => star (T i) * T i)

/-- A finite sum of star-orthogonal contractions has norm at most the square root of its cardinality. -/
theorem orthogonal_contractions_sum_norm_le {J : Type*} (s : Finset J) (T : J → A)
    (hT : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → star (T i) * T j = 0)
    (hn : ∀ i ∈ s, ‖T i‖ ≤ 1) : ‖∑ i ∈ s, T i‖ ≤ Real.sqrt s.card := by
  have hs := orthogonal_sum_norm_sq_le s T hT
  have hb : (∑ i ∈ s, ‖T i‖ ^ 2) ≤ (s.card : ℝ) := by
    calc
      _ ≤ ∑ i ∈ s, (1 : ℝ) := Finset.sum_le_sum (fun i hi => by
        nlinarith [hn i hi, norm_nonneg (T i)])
      _ = _ := by simp
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) s.card),
    Real.sqrt_nonneg (s.card : ℝ)]

/-- Two orthogonal contraction families give the creation-plus-adjoint norm bound. -/
theorem creation_adjoint_sum_norm_le {J : Type*} (s : Finset J) (C D : J → A)
    (hC : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → star (C i) * C j = 0)
    (hD : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → star (D i) * D j = 0)
    (hnC : ∀ i ∈ s, ‖C i‖ ≤ 1) (hnD : ∀ i ∈ s, ‖D i‖ ≤ 1) :
    ‖∑ i ∈ s, (C i + star (D i))‖ ≤ 2 * Real.sqrt s.card := by
  rw [Finset.sum_add_distrib, ← star_sum]
  have ha := norm_add_le (∑ i ∈ s, C i) (star (∑ i ∈ s, D i))
  rw [norm_star] at ha
  linarith [orthogonal_contractions_sum_norm_le s C hC hnC,
    orthogonal_contractions_sum_norm_le s D hD hnD]
end FreeComplements
