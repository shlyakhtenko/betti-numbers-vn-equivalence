import Microstates.MatrixEnergy
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal

/-!
# Lemma 2.5 in the state cut out by a finite projection

Write φ(a) = Tr(pap). In its GNS space the vector of p u(g) represents
p u(g) p. Only the scalar overlap identity on group elements is needed.
-/

namespace Microstates.TraceBessel
open Complementation Blocks MatrixTrace MatrixL2
open scoped InnerProductSpace ComplexOrder
noncomputable section
variable {N F G : Type*} [CStarAlgebra N] [PartialOrder N] [StarOrderedRing N]
  [Fintype F] [Group G] [DecidableEq G] (φ : N →ₚ[ℂ] ℂ)

def vec (a : N) : φ.GNS := ↑(φ.toPreGNS a)

theorem pair (a b : N) : ⟪vec φ a, vec φ b⟫_ℂ = φ (star a * b) := by
  unfold vec
  rw [UniformSpace.Completion.inner_coe]
  rfl

theorem square (a : N) : ‖vec φ a‖ ^ 2 = (φ (star a * a)).re := by
  rw [← pair, @norm_sq_eq_re_inner ℂ]
  rfl

variable {p : N} {u : G → N} {q ψ : G → ℝ} {Q : F → F → N}
  (hp : IsStarProjection p)
  (ov : ∀ g h, φ (star (u h) * p * u g) = if g = h then (q g : ℂ) else 0)
  (cut : ∀ i j, p * Q i j = Q i j)
  (proj : ∀ j, ∑ i, star (Q i j) * Q i j = Q j j)

include hp in
theorem compressed (a b : N) :
    ⟪vec φ (p * a), vec φ (p * b)⟫_ℂ = φ (star a * p * b) := by
  rw [pair, star_mul, hp.isSelfAdjoint.star_eq, ← mul_assoc,
    mul_assoc (star a) p p, hp.isIdempotentElem.eq]

include proj in
theorem mass : ∑ ij : F × F, ‖vec φ (Q ij.1 ij.2)‖ ^ 2 = ∑ j, (φ (Q j j)).re := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [square, ← Complex.re_sum, ← map_sum, proj]

local notation "H" => PiLp 2 (fun _ : F => GroupHilbert G)

include hp ov cut proj in
theorem estimate {P X : H →L[ℂ] H} (hP : IsStarProjection P) (hX : 0 ≤ X) (hle : X ≤ P)
    (density : ∀ g i j, φ (star (u g) * Q i j) = block X i j (groupDelta (1 : G)) g)
    (trace : ∑ j, (φ (Q j j)).re = tr X)
    (bound : ∀ g, q g ≤ Real.exp (-ψ g)) (hψ : ∀ g, 0 ≤ ψ g) :
    (∑' g, (Real.exp (ψ g) - 1) * OneVector.mass (coeff X) g) ≤ tr (X - X ^ 2) ∧
      tr (X - X ^ 2) ≤ tr (P - X) := by
  refine MatrixEnergy.exponential_energy (v := fun g => vec φ (p * u g))
    (x := fun ij => vec φ (Q ij.1 ij.2)) ?_ ?_ ?_ ((mass φ proj).trans trace) hP hX hle hψ
  · intro g h ne
    rw [compressed φ hp, ov, if_neg (Ne.symm ne)]
  · intro g
    rw [square, ← pair, compressed φ hp, ov, if_pos rfl, Complex.ofReal_re]
    exact bound g
  · intro g i j
    rw [pair, star_mul, hp.isSelfAdjoint.star_eq, mul_assoc, cut, density]

end
end Microstates.TraceBessel
