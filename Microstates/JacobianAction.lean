import Microstates.RightAction
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace Microstates.JacobianAction
open scoped ComplexOrder
open TracialAction RightAction
noncomputable section
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : A →ₚ[ℂ] ℂ) (ht : ∀ a b, φ (a*b) = φ (b*a))

def L : A →L[ℂ] (φ.GNS →L[ℂ] φ.GNS) :=
  φ.gnsStarAlgHom.toLinearMap.mkContinuous 1 (fun x => by
    rw [one_mul]
    exact NonUnitalStarAlgHom.norm_apply_le φ.gnsStarAlgHom x)

include ht in
theorem norm_conjugate (x : φ.GNS) : ‖conjugate φ x‖ = ‖x‖ := by
  revert x
  refine RightAction.induction φ (isClosed_eq (continuous_conjugate φ).norm continuous_norm) ?_
  intro a
  rw [conjugate_embed φ ht]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [TracialAction.norm_sq,TracialAction.norm_sq,star_star,ht]

def R (ht : ∀ a b, φ (a*b) = φ (b*a)) : A →L[ℂ] (φ.GNS →L[ℂ] φ.GNS) :=
  LinearMap.mkContinuous
    ({ toFun := op φ ht
       map_add' := by
         intro a b
         apply ContinuousLinearMap.ext
         refine RightAction.induction φ (isClosed_eq (by fun_prop) (by fun_prop)) ?_
         intro x
         rw [ContinuousLinearMap.add_apply,op_embed,op_embed,op_embed,mul_add,map_add]
       map_smul' := by
         intro z a
         apply ContinuousLinearMap.ext
         refine RightAction.induction φ (isClosed_eq (by fun_prop) (by fun_prop)) ?_
         intro x
         simp only [RingHom.id_apply,ContinuousLinearMap.smul_apply,op_embed,mul_smul_comm,map_smul]
     } : A →ₗ[ℂ] (φ.GNS →L[ℂ] φ.GNS)) 1 (by
       intro a
       rw [one_mul]
       apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
       intro x
       change ‖conjugate φ (φ.gnsStarAlgHom (star a) (conjugate φ x))‖ ≤ _
       rw [norm_conjugate φ ht]
       refine ((φ.gnsStarAlgHom (star a)).le_opNorm _).trans ?_
       rw [norm_conjugate φ ht]
       exact mul_le_mul_of_nonneg_right
         ((NonUnitalStarAlgHom.norm_apply_le φ.gnsStarAlgHom _).trans_eq (norm_star a))
         (norm_nonneg _))

theorem left (a b : A) : L φ a (embed φ b) = embed φ (a*b) := TracialAction.left φ a b

theorem right (a b : A) : R φ ht a (embed φ b) = embed φ (b*a) := op_embed φ ht a b

end
end Microstates.JacobianAction
