import Microstates.CutRows

namespace Microstates.RowSupport
open CutRows
open scoped ComplexOrder
variable {F N B : Type*} [Fintype F] [CStarAlgebra N] [PartialOrder N] [StarOrderedRing N]
  [Ring B] [StarRing B] [Algebra ℂ B] (φ : N →ₚ[ℂ] ℂ)
  (f : B →⋆ₐ[ℂ] N) {Q : Matrix F F N} {P : Matrix F F B}

omit [PartialOrder N] [StarOrderedRing N] in
theorem act (adj : ∀ i j, star (P i j) = P j i)
    (s : ∀ j k, ∑ i, f (P j i) * Q i k = Q j k) (x : F → B) (k : F) :
    row Q (fun i => f ((P.mulVec x) i)) k = row Q (fun i => f (x i)) k := by
  simp only [row, Matrix.mulVec, dotProduct, map_sum, map_mul, star_sum, star_mul,
    ← map_star, adj, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, s]

theorem supported (adj : ∀ i j, star (P i j) = P j i)
    (s : ∀ j k, ∑ i, f (P j i) * Q i k = Q j k) (x : F → B) :
    U φ Q (fun i => f ((P.mulVec x) i)) = U φ Q (fun i => f (x i)) := by
  apply PiLp.ext
  intro k
  exact congrArg (TraceBessel.vec φ) (act f adj s x k)

end Microstates.RowSupport
