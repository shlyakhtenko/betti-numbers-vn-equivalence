import Microstates.ICCAverage
import Microstates.StageIdentification

/-! A nonzero common trace coefficient detects a nonzero averaged operator. -/
namespace Microstates.TraceDetect
open Complementation WithLp FreeICC StageIdentification StageDensity CanonicalTrace
open scoped ComplexOrder
variable {G F : Type*} [Group G] [Fintype F]

open CStarAbsorption
local instance (D : Type*) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type*) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)

theorem conjugate (a : Alg G) (g : G) :
    column ((regular G g).val * a * (regular G g⁻¹).val) =
      leftRegular g (rightRegular g (column a)) := by
  change leftRegular g (a.val (leftRegular g⁻¹ (groupDelta 1))) = _
  rw [leftRegular_delta,mul_one,groupVonNeumann_apply_delta a.property,inv_inv]
  rfl

set_option maxHeartbeats 1200000 in
theorem detect (icc : ∀ g : G, g ≠ 1 → (conjugates g).Infinite)
    (a b : F → Alg G)
    (he : ∀ i, groupVectorFunctional (b i).val = groupVectorFunctional (a i).val)
    (i : F) (hi : groupVectorFunctional (a i).val ≠ 0) :
    ∃ g : G, ∑ j, star (b j) * (regular G g).val * a j ≠ 0 := by
  by_contra! hz
  let z := toLp 2 fun j => column (a j)
  let w := toLp 2 fun j => column (b j)
  have h (g : G) : inner ℂ w (ICCAverage.act g z) = 0 := by
    rw [PiLp.inner_apply]
    have eq (j : F) : inner ℂ (w j) (ICCAverage.act g z j) =
        (state G).positiveMap (star (b j) * (regular G g).val * a j * (regular G g⁻¹).val) := by
      change inner ℂ (column (b j)) (leftRegular g (rightRegular g (column (a j)))) = _
      rw [← conjugate, mul_assoc (star (b j)), mul_assoc (star (b j))]
      exact (groupVectorFunctional_star_mul (b j).val ((regular G g).val * a j * (regular G g⁻¹).val).val).symm
    simp_rw [eq]
    rw [← map_sum, ← Finset.sum_mul, hz, zero_mul, map_zero]
  have e := ICCAverage.average icc z w h
  change ∑ j, star (column (b j) 1) * column (a j) 1 = 0 at e
  have col (x : Alg G) : column x 1 = groupVectorFunctional x.val := by
    rw [groupVectorFunctional, groupDelta_inner]
    rfl
  simp_rw [col,he] at e
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => star_mul_self_nonneg (groupVectorFunctional (a j).val))).mp e i (Finset.mem_univ i)
  exact hi ((CStarRing.star_mul_self_eq_zero_iff _).mp hzero)

end Microstates.TraceDetect
