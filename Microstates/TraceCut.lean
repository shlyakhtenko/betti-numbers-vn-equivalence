import Microstates.StateEnergy

/-! Lemma 2.5 for a trace-one projection. Only values on the finite ideal
are used. The trace may be assigned arbitrary values off its domain. -/
namespace Microstates.TraceCut
open Complementation Blocks MatrixTrace MatrixL2
open scoped ComplexOrder
variable {N F G : Type*} [CStarAlgebra N] [PartialOrder N] [StarOrderedRing N]
  [Fintype F] [DecidableEq F] [Group G] [DecidableEq G]
  (T : N → ℂ) (φ : N →ₚ[ℂ] ℂ) {p : N}
  (cycle : ∀ a b, T (a * p * b) = φ (b * a))
  (u : G →* N) (inv : ∀ g, star (u g) = u g⁻¹)
  {q ψ : G → ℝ} {Q : Matrix F F N}

omit [PartialOrder N] [StarOrderedRing N] in
theorem right (hp : IsStarProjection p) (hQ : IsStarProjection Q)
    (cut : Matrix.diagonal (fun _ : F => p) * Q = Q) (i j : F) :
    Q i j * p = Q i j := by
  have e := congrArg star cut
  rw [star_mul, hQ.isSelfAdjoint.star_eq] at e
  simpa [Matrix.star_eq_conjTranspose,
    Matrix.mul_diagonal, hp.isSelfAdjoint.star_eq] using
    congrArg (fun A : Matrix F F N => A i j) e

local notation "H" => PiLp 2 (fun _ : F => GroupHilbert G)

include cycle inv in
theorem exponential {P X : H →L[ℂ] H} (hp : IsStarProjection p) (hQ : IsStarProjection Q)
    (cut : Matrix.diagonal (fun _ : F => p) * Q = Q)
    (hP : IsStarProjection P) (hX : 0 ≤ X) (hle : X ≤ P)
    (overlap : ∀ g k, T (u k * p * u g * p * star (u g)) =
      if k = 1 then (q g : ℂ) else 0)
    (density : ∀ g i j, T (Q i j * star (u g)) = block X i j (groupDelta (1 : G)) g)
    (bound : ∀ g, q g ≤ Real.exp (-ψ g)) (hψ : ∀ g, 0 ≤ ψ g) :
    (∑' g, (Real.exp (ψ g) - 1) * OneVector.mass (coeff X) g) ≤ tr (X - X ^ 2) ∧
      tr (X - X ^ 2) ≤ tr (P - X) := by
  refine StateEnergy.energy φ u inv ?_ hp hQ cut hP hX hle ?_ bound hψ
  · intro g k
    have h := overlap g k
    rw [cycle] at h
    simpa only [mul_assoc] using h
  · intro g i j
    rw [← cycle, right hp hQ cut, density]

end Microstates.TraceCut
