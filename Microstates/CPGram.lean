import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Finite Gram factorizations under completely positive maps

A single row realizes the Gram matrix before applying E. Complete positivity
and the positive square root give the required square factor after applying E.
-/

namespace Microstates.CPGram

open scoped CStarAlgebra Matrix

variable {A B G I : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- A Gram matrix on an arbitrary finite index type is positive. -/
theorem gram_nonneg [Fintype I] (v : I → A) :
    0 ≤ CStarMatrix.ofMatrix (Matrix.of fun i j => star (v i) * v j) := by
  classical
  rcases isEmpty_or_nonempty I with he | ⟨⟨k⟩⟩
  · exact le_of_eq (CStarMatrix.ext fun i => isEmptyElim i)
  let X : CStarMatrix I I A :=
    CStarMatrix.ofMatrix (Matrix.of fun i j => if i = k then v j else 0)
  have h : star X * X = CStarMatrix.ofMatrix (Matrix.of fun i j => star (v i) * v j) := by
    apply CStarMatrix.ext
    intro i j
    rw [CStarMatrix.mul_apply, Fintype.sum_eq_single k]
    · simp [CStarMatrix.star_apply, X]
    · intro l hl
      simp [CStarMatrix.star_apply, X, hl]
  rw [← h]
  exact star_mul_self_nonneg X

private theorem factor_nonneg {D : Type*} [NonUnitalCStarAlgebra D] [PartialOrder D]
    [StarOrderedRing D] {a : D} (ha : 0 ≤ a) : ∃ b, a = star b * b :=
  CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha

/-- Every finite principal submatrix of the image kernel factors as Yᴴ Y. -/
theorem factor (E : A →CP B) (V : G → A) (s : Finset G) :
    ∃ Y : Matrix s s B,
      (Matrix.of fun g h => E (star (V g) * V h)).submatrix Subtype.val Subtype.val = Yᴴ * Y := by
  have h := E.map_cstarMatrix_nonneg _ (gram_nonneg fun i : s => V i.val)
  obtain ⟨Y, hY⟩ := factor_nonneg h
  exact ⟨CStarMatrix.ofMatrix.symm Y, congrArg CStarMatrix.ofMatrix.symm hY⟩

end Microstates.CPGram
