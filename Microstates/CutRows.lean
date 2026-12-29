import Microstates.TraceBessel

/-! Right multiplication by a projection in the centralizer of a state. -/
namespace Microstates.CutRows
open scoped InnerProductSpace ComplexOrder
open TraceBessel
noncomputable section
variable {F N : Type*} [Fintype F] [CStarAlgebra N] [PartialOrder N] [StarOrderedRing N]
  (φ : N →ₚ[ℂ] ℂ) (Q : Matrix F F N)
local notation "K" => PiLp 2 (fun _ : F => φ.GNS)

def row (x : F → N) (k : F) := ∑ i, star (x i) * Q i k

def U : (F → N) →ₗ⋆[ℂ] K where
  toFun x := WithLp.toLp 2 fun k => vec φ (row Q x k)
  map_add' x y := by
    apply PiLp.ext
    intro k
    change vec φ (row Q (x+y) k) = vec φ (row Q x k) + vec φ (row Q y k)
    simp only [vec, row, Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib,
      map_add, UniformSpace.Completion.coe_add]
  map_smul' a x := by
    apply PiLp.ext
    intro k
    change vec φ (row Q (a • x) k) = star a • vec φ (row Q x k)
    simp only [vec, row, Pi.smul_apply, star_smul, smul_mul_assoc, ← Finset.smul_sum,
      map_smul, UniformSpace.Completion.coe_smul]

variable {Q} (hQ : IsStarProjection Q) (central : ∀ i j a, φ (Q i j * a) = φ (a * Q i j))

omit [StarOrderedRing N] [PartialOrder N] in
include hQ in
theorem reduce (x : F → N) (j : F) :
    ∑ k, Q j k * star (row Q x k) = star (row Q x j) := by
  have adj (i k : F) : star (Q i k) = Q k i :=
    congrArg (fun A : Matrix F F N => A k i) hQ.isSelfAdjoint.star_eq
  simp only [row, star_sum, star_mul, star_star, adj, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [← mul_assoc, ← Finset.sum_mul]
  change (Q * Q) j i * x i = _
  rw [hQ.isIdempotentElem.eq]

include hQ central in
theorem inner (x y : F → N) :
    ⟪U φ Q x, U φ Q y⟫_ℂ = ∑ j, φ (star (row Q x j) * star (y j)) := by
  rw [PiLp.inner_apply]
  change (∑ k, ⟪vec φ (row Q x k), vec φ (row Q y k)⟫_ℂ) = _
  have e (k : F) : φ (star (row Q x k) * row Q y k) =
      ∑ j, φ (Q j k * star (row Q x k) * star (y j)) := by
    rw [show row Q y k = ∑ j, star (y j) * Q j k from rfl]
    rw [Finset.mul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_assoc (Q j k), central, mul_assoc]
  simp only [pair, e]
  rw [Finset.sum_comm]
  simp only [← map_sum, ← Finset.sum_mul, reduce hQ]

include hQ central in
theorem contraction (x : F → N) :
    ‖U φ Q x‖ ^ 2 ≤ ∑ j, (φ (x j * star (x j))).re := by
  let v : K := WithLp.toLp 2 (fun j => vec φ (star (x j)))
  have e : ⟪U φ Q x, U φ Q x⟫_ℂ = ⟪U φ Q x, v⟫_ℂ := by
    rw [inner φ hQ central, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ => (pair φ (row Q x j) (star (x j))).symm
  have h : ‖U φ Q x‖ ≤ ‖v‖ := by
    by_cases z : ‖U φ Q x‖ = 0
    · rw [z]; exact norm_nonneg _
    apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm z))
    rw [← sq, @norm_sq_eq_re_inner ℂ, e]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun j _ => ?_
  change ‖vec φ (star (x j))‖ ^ 2 = _
  rw [square, star_star]

end
end Microstates.CutRows
