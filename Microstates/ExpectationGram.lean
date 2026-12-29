import Microstates.TraceDistance
import Microstates.CPGram
import Mathlib.Data.Complex.BigOperators

/-!
# Local Gram factorizations from the expectation identities

On the closed subalgebra, faithfulness tests positivity by diagonal
matrix coefficients after compression. The bimodule identities turn
each of these coefficients into a trace of a square in the ambient
algebra. Complete positivity of the expectation is not an input.
-/

namespace Microstates.ExpectationGram

open TraceDistance
open scoped Matrix

/-- Test a self-adjoint element on the square root of its negative part. -/
private theorem criterion {R : Type*} [NonUnitalCStarAlgebra R] [PartialOrder R]
    [StarOrderedRing R] {x : R} (hx : IsSelfAdjoint x) (P : R → Prop)
    (ht : ∀ y, P (star y * x * y)) (hf : ∀ z, P (-(star z * z)) → z = 0) :
    ∃ z, x = star z * z := by
  apply CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
  apply (CFC.negPart_eq_zero_iff x hx).mp
  let y := CFC.sqrt x⁻
  have hy : star y = y := (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
  have hyy : y * y = x⁻ := CFC.sqrt_mul_sqrt_self _ (CFC.negPart_nonneg _)
  have hz : y * x⁺ = 0 := by
    apply (CStarRing.star_mul_self_eq_zero_iff _).mp
    rw [star_mul, hy, ← mul_assoc, mul_assoc _ y y, hyy, mul_assoc, CFC.negPart_mul_posPart,
      mul_zero]
  have h : star y * x * y = -(star x⁻ * x⁻) := by
    calc
      _ = y * (x⁺ - x⁻) * y := by rw [hy, CFC.posPart_sub_negPart x hx]
      _ = -(y * x⁻ * y) := by rw [mul_sub, hz, zero_sub, neg_mul]
      _ = _ := by
        rw [(CFC.negPart_nonneg x).isSelfAdjoint.star_eq, ← hyy]
        simp only [mul_assoc]
  exact hf _ (h ▸ ht y)

variable {A G I : Type*} [CStarAlgebra A] {τ : A →ₗ[ℂ] ℂ}
    {D : StarSubalgebra ℂ A} {E : A → A}

/-- Pairing an expected Gram entry against two subalgebra elements. -/
theorem pairing (hE : IsExpectation τ D E) (d e : D) (x y : A) :
    τ (star d.val * E (star x * y) * e.val) = τ (star (x * d.val) * (y * e.val)) := by
  rw [← hE.mul_left _ (star_mem d.property), ← hE.mul_right _ e.property,
    hE.preserves, star_mul]
  simp only [mul_assoc]

variable [Fintype I]

/-- The trace of the quadratic form equals the trace of a single square. -/
theorem quadratic (hE : IsExpectation τ D E) (v : I → A) (d : I → D) :
    (τ (∑ j, ∑ i, star (d i).val * E (star (v i) * v j) * (d j).val)).re =
      square τ (∑ i, v i * (d i).val) := by
  rw [square, star_sum, Finset.mul_sum]
  simp only [Finset.sum_mul, map_sum, pairing hE]

/-- Factor the finite matrix over the subalgebra itself. -/
theorem finite_factor (hD : IsClosed (D : Set A)) (hE : IsExpectation τ D E)
    (hp : ∀ x, 0 ≤ square τ x) (hf : ∀ x, square τ x = 0 → x = 0) (v : I → A) :
    ∃ Y : Matrix I I D, ∀ i j, E (star (v i) * v j) = ((Yᴴ * Y) i j).val := by
  classical
  letI : CStarAlgebra D := StarSubalgebra.cstarAlgebra D
  letI := CStarAlgebra.spectralOrder D
  letI := CStarAlgebra.spectralOrderedRing D
  let B : CStarMatrix I I D :=
    CStarMatrix.ofMatrix (Matrix.of fun i j => ⟨E (star (v i) * v j), hE.mem _⟩)
  have hb : IsSelfAdjoint B := by
    apply CStarMatrix.ext
    intro i j
    apply Subtype.ext
    change star (E (star (v j) * v i)) = E (star (v i) * v j)
    rw [← hE.star_eq, star_mul, star_star]
  let P := fun M : CStarMatrix I I D => ∀ i, 0 ≤ (τ (D.subtype (M i i))).re
  have ht : ∀ Y, P (star Y * B * Y) := by
    intro Y k
    change 0 ≤ (τ (D.subtype ((star Y * B * Y) k k))).re
    simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, Finset.sum_mul, map_sum, map_mul,
      map_star]
    have h := (quadratic hE v (fun i => Y i k)).symm ▸ hp (∑ i, v i * (Y i k).val)
    simp only [map_sum] at h
    exact h
  have hz : ∀ Y, P (-(star Y * Y)) → Y = 0 := by
    intro Y h
    apply CStarMatrix.ext
    intro i j
    have hj := h j
    simp only [CStarMatrix.neg_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply, map_neg,
      map_sum, map_mul, map_star, Complex.neg_re, Complex.re_sum, neg_nonneg] at hj
    have hle : (∑ k, square τ (Y k j).val) ≤ 0 := hj
    have hpos (k : I) (_ : k ∈ Finset.univ) := hp (Y k j).val
    have he := le_antisymm hle (Finset.sum_nonneg hpos)
    exact Subtype.ext (hf _ ((Finset.sum_eq_zero_iff_of_nonneg hpos).mp he i (Finset.mem_univ i)))
  obtain ⟨Y, hY⟩ := criterion hb P ht hz
  refine ⟨CStarMatrix.ofMatrix.symm Y, fun i j => ?_⟩
  exact congrArg (fun Z : CStarMatrix I I D => (Z i j).val) hY

/-- Local factorization in the ambient algebra in the form used by GramTrace. -/
theorem factor (hD : IsClosed (D : Set A)) (hE : IsExpectation τ D E)
    (hp : ∀ x, 0 ≤ square τ x) (hf : ∀ x, square τ x = 0 → x = 0)
    (V : G → A) (s : Finset G) :
    ∃ Y : Matrix s s A,
      (Matrix.of fun g h => E (star (V g) * V h)).submatrix Subtype.val Subtype.val = Yᴴ * Y := by
  obtain ⟨Y, hY⟩ := finite_factor hD hE hp hf (fun g : s => V g.val)
  refine ⟨Y.map D.subtype, Matrix.ext fun i j => ?_⟩
  change E (star (V i.val) * V j.val) = _
  rw [hY]
  change D.subtype ((Yᴴ * Y) i j) = _
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, map_sum, map_mul,
    map_star]

end Microstates.ExpectationGram
