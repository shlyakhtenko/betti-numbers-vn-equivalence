import Microstates.JacobianProjection
import Microstates.JacobianBounds

namespace Microstates.JacobianExpectation
open JacobianSecant JacobianTuple JacobianProjection JacobianBounds
open scoped ComplexOrder
noncomputable section
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : A →ₚ[ℂ] ℂ) (ht : ∀ a b, φ (a*b) = φ (b*a)) {n m : ℕ}
    (B : StarSubalgebra ℂ A) (Y : Fin n → A)

def diagonal (n : ℕ) : Vec φ n →ₗ[ℂ] Vec φ n where
  toFun v := WithLp.toLp 2 (fun i => (space φ B).starProjection (v i))
  map_add' x y := PiLp.ext fun i => map_add _ (x i) (y i)
  map_smul' z x := PiLp.ext fun i => map_smul _ z (x i)

theorem contract (x : Vec φ n) : ‖diagonal φ B n x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
    ((space φ B).norm_starProjection_apply_le (x i)) 2

def project (n : ℕ) : Vec φ n →L[ℂ] Vec φ n :=
  (diagonal φ B n).mkContinuous 1 (fun x => (contract φ B x).trans_eq (one_mul _).symm)

variable (hy : ∀ i, Y i ∈ B)

omit [PartialOrder A] [StarOrderedRing A] in
include hy in
theorem inside (p : Expr n) : eval Y p ∈ B := by
  induction p with
  | atom i => exact hy i
  | scalar a => exact B.smul_mem (one_mem B) a
  | add _ _ h k => exact B.add_mem h k
  | mul _ _ h k => exact B.mul_mem h k

include hy in
theorem row (p : Expr n) (v : Vec φ n) :
    JacobianSecant.diff φ ht Y Y p (project φ B n v) =
      (space φ B).starProjection (JacobianSecant.diff φ ht Y Y p v) := by
  induction p with
  | atom i => rfl
  | scalar a => simp [JacobianSecant.diff]
  | add _ _ h k => simp only [JacobianSecant.diff,ContinuousLinearMap.add_apply,h,k,map_add]
  | mul p q h k =>
    simp only [JacobianSecant.diff,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
      h,k,left_comm φ B (inside B Y hy p),right_comm φ ht B (inside B Y hy q),map_add]

include hy in
theorem intertwine (P : Fin m → Expr n) (v : Vec φ n) :
    matrix φ ht P Y Y (project φ B n v) = project φ B m (matrix φ ht P Y Y v) := by
  apply PiLp.ext
  intro i
  change _ = (space φ B).starProjection (matrix φ ht P Y Y v i)
  rw [JacobianTuple.apply,JacobianTuple.apply,row φ ht B Y hy]

include hy in
theorem fixed (P : Fin m → Expr n) :
    project φ B m (lift φ (fun i => eval Y (P i))) = lift φ (fun i => eval Y (P i)) := by
  apply PiLp.ext
  intro i
  exact (space φ B).starProjection_eq_self_iff.mpr (JacobianProjection.mem φ B (inside B Y hy (P i)))

end
end Microstates.JacobianExpectation
