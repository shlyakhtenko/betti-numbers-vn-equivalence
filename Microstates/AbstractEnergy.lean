import Microstates.CutPair
import Microstates.TraceCut
import Complementation.Operator.RegularTrace

/-! Lemma 2.5. The trace is used only on the ideal of the finite projection p.
The density pairing is stated entrywise against all of L(G), equivalently
against all matrix tests. The estimate works for every subprojection of
the intersection and requires no commutation of translates. -/

namespace Microstates.AbstractEnergy
open Complementation Blocks MatrixTrace MatrixL2 CutColumn
open scoped ComplexOrder
noncomputable section
variable {F G N : Type*} [Group G] [Fintype F] [DecidableEq F]
  [CStarAlgebra N] [PartialOrder N] [StarOrderedRing N]
  (T : N → ℂ) (φ : N →ₚ[ℂ] ℂ) (f : (groupVonNeumannAlgebra G).toStarSubalgebra →⋆ₐ[ℂ] N)
  {p : N} (hp : IsStarProjection p) (cycle : ∀ a b, T (a * p * b) = φ (b * a))
  {Q : Matrix F F N} (hQ : IsStarProjection Q)
  (cut : Matrix.diagonal (fun _ : F => p) * Q = Q)

def u : G →* N where
  toFun g := f (unit g)
  map_one' := by
    have e : unit (1 : G) = 1 := Subtype.ext leftRegularOperator_one
    rw [e, map_one]
  map_mul' g h := by rw [← CutPair.mul, map_mul]

omit [StarOrderedRing N] in
include cycle cut in
theorem compress (i j : F) (a : N) : T (Q i j * a) = φ (Q i j * a) := by
  have c : p * Q i j = Q i j := by
    simpa only [Matrix.diagonal_mul] using congrArg (fun A : Matrix F F N => A i j) cut
  simpa only [one_mul, mul_one, ← mul_assoc, c] using cycle 1 (Q i j * a)

omit [StarOrderedRing N] in
include hp cycle hQ cut in
theorem central (i j : F) (a : N) : φ (Q i j * a) = φ (a * Q i j) := by
  rw [← compress T φ cycle cut, ← cycle, TraceCut.right hp hQ cut]

variable {q ψ : G → ℝ} (normal : q 1 = 1)
  (overlap : ∀ g a, T (f a * p * u f g * p * star (u f g)) =
    (q g : ℂ) * groupVectorFunctional a.val)

omit [StarOrderedRing N] in
include hp cycle normal overlap in
theorem restriction (a) : φ (f a) = groupVectorFunctional a.val := by
  have e := overlap 1 a
  rw [map_one, star_one, mul_one, mul_one, mul_assoc, hp.isIdempotentElem.eq,
    normal, Complex.ofReal_one, one_mul] at e
  simpa only [mul_one, one_mul, e] using (cycle (f a) 1).symm

local notation "H" => PiLp 2 (fun _ : F => GroupHilbert G)

set_option maxHeartbeats 900000 in
include hp cycle hQ cut normal overlap in
theorem lemma25 {P : H →L[ℂ] H} (m : InAlgebra P) (proj : IsStarProjection P)
    (support : ∀ j k, ∑ i, f (entries m j i) * Q i k = Q j k)
    (bound : ∀ g, q g ≤ Real.exp (-ψ g)) (pos : ∀ g, 0 ≤ ψ g) :
    ∃ X : H →L[ℂ] H, InAlgebra X ∧ 0 ≤ X ∧ X ≤ P ∧
      (∀ i j (a : (groupVonNeumannAlgebra G).toStarSubalgebra), groupVectorFunctional (block X i j * a.val) = T (Q i j * f a)) ∧
      (∑' g, (Real.exp (ψ g) - 1) * OneVector.mass (coeff X) g) ≤ tr (X - X ^ 2) ∧
      tr (X - X ^ 2) ≤ tr (P - X) := by
  classical
  have c := central T φ hp cycle hQ cut
  have r := restriction T φ f hp cycle normal overlap
  let X := AntiGram.X (RowDensity.V φ f Q)
  have le : X ≤ P := RowDensity.order φ f hQ c r m proj support
  have den (i j : F) (a : (groupVonNeumannAlgebra G).toStarSubalgebra) :
      groupVectorFunctional (block X i j * a.val) = T (Q i j * f a) := by
    rw [compress T φ cycle cut]
    exact CutPair.density φ f hQ c r i j a
  refine ⟨X, CutPair.member φ f hQ c r, AntiGram.nonneg _, le, den,
    TraceCut.exponential T φ cycle (u f) ?_ hp hQ cut proj (AntiGram.nonneg _) le
      ?_ ?_ bound pos⟩
  · intro g
    change star (f (unit g)) = f (unit g⁻¹)
    rw [← map_star, CutPair.inv]
  · intro g k
    have e := overlap g (unit k)
    change T (u f k * p * u f g * p * star (u f g)) =
      (q g : ℂ) * groupVectorFunctional (leftRegularOperator k) at e
    rw [e, groupVectorFunctional_regular]
    split <;> simp
  · intro g i j
    have e := den i j (star (unit g))
    rw [map_star] at e
    exact e.symm.trans (Coefficients.coefficient_eq ⟨block X i j, CutPair.member φ f hQ c r i j⟩ g)

end
end Microstates.AbstractEnergy
