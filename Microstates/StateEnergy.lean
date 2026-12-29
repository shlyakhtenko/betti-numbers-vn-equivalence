import Microstates.TraceBessel

/-! The overlap and density equations of Lemma 2.5 tested on single group elements.
Cyclicity writes Tr(a p g p g*) as φ(g* a p g) with φ(b) = Tr(p b p). -/

namespace Microstates.StateEnergy
open Complementation Blocks MatrixTrace MatrixL2
open scoped ComplexOrder
variable {N F G : Type*} [CStarAlgebra N] [PartialOrder N] [StarOrderedRing N]
  [Fintype F] [Group G] [DecidableEq G] (φ : N →ₚ[ℂ] ℂ)
  {p : N} (u : G →* N) (inv : ∀ g, star (u g) = u g⁻¹)
  {q ψ : G → ℝ}
  (overlap : ∀ g k, φ (star (u g) * u k * p * u g) =
    if k = 1 then (q g : ℂ) else 0)

omit [StarOrderedRing N] in
include inv overlap in
theorem gram (g h : G) :
    φ (star (u h) * p * u g) = if g = h then (q g : ℂ) else 0 := by
  simpa only [inv, ← map_mul, inv_mul_cancel_left, mul_inv_eq_one] using overlap g (g * h⁻¹)

variable [DecidableEq F] {Q : Matrix F F N}

omit [PartialOrder N] [StarOrderedRing N] [DecidableEq F] in
theorem columns (hQ : IsStarProjection Q) (j : F) :
    ∑ i, star (Q i j) * Q i j = Q j j := by
  change (star Q * Q) j j = _
  rw [hQ.isSelfAdjoint.star_eq, hQ.isIdempotentElem.eq]

local notation "H" => PiLp 2 (fun _ : F => GroupHilbert G)

include inv overlap in
theorem energy {P X : H →L[ℂ] H} (hp : IsStarProjection p) (hQ : IsStarProjection Q)
    (cut : Matrix.diagonal (fun _ : F => p) * Q = Q)
    (hP : IsStarProjection P) (hX : 0 ≤ X) (hle : X ≤ P)
    (density : ∀ g i j, φ (star (u g) * Q i j) = block X i j (groupDelta (1 : G)) g)
    (bound : ∀ g, q g ≤ Real.exp (-ψ g)) (hψ : ∀ g, 0 ≤ ψ g) :
    (∑' g, (Real.exp (ψ g) - 1) * OneVector.mass (coeff X) g) ≤ tr (X - X ^ 2) ∧
      tr (X - X ^ 2) ≤ tr (P - X) := by
  refine TraceBessel.estimate φ hp (gram φ u inv overlap) ?_ (columns hQ)
    hP hX hle density ?_ bound hψ
  · intro i j
    simpa only [Matrix.diagonal_mul] using congrArg (fun A : Matrix F F N => A i j) cut
  · apply Finset.sum_congr rfl
    intro j _
    simpa only [map_one, star_one, one_mul, groupVectorFunctional, groupDelta_inner]
      using congrArg Complex.re (density 1 j j)

end Microstates.StateEnergy
