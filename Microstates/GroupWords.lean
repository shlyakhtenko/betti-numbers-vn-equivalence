import Microstates.GroupLetters

namespace Microstates.GroupWords
open JacobianSecant JacobianTuple PositiveRelators GroupLetters TracialAction RightAction
open scoped ComplexOrder
noncomputable section
variable {G A : Type} [Group G] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : A →ₚ[ℂ] ℂ) (ht : ∀ a b, φ (a*b) = φ (b*a)) {m : ℕ}
    (q : FreeGroup (Fin m) →* G) (u : G →* A)

def poly : List (Fin (m+m)) → Expr (m+m)
  | [] => .scalar 1
  | i :: w => .mul (letter m i) (poly w)

def relation (w : List (Fin (m+m))) := Expr.add (poly w) (.scalar (-1))

def g (q : FreeGroup (Fin m) →* G) (w : List (Fin (m+m))) := doubled q (word w)

theorem cons (i : Fin (m+m)) (w : List (Fin (m+m))) :
    g q (i::w) = doubled q (FreeGroup.of i) * g q w := by
  rw [g,g,word,word,List.map_cons,List.prod_cons,map_mul]

variable (hu : ∀ a, star (u a) = u a⁻¹)

omit [PartialOrder A] [StarOrderedRing A] in
include hu in
theorem value (w : List (Fin (m+m))) : eval (cart q u) (poly w) = u (g q w) := by
  induction w with
  | nil => simp [poly,eval,g,word]
  | cons i w ih => rw [poly,eval,evaluate q u hu,ih,cons,map_mul]

omit [PartialOrder A] [StarOrderedRing A] in
include hu in
theorem vanishes (w : List (Fin (m+m))) (hw : doubled q (word w) = 1) :
    eval (cart q u) (relation w) = 0 := by
  rw [relation,eval,value q u hu,g,hw,map_one,eval,neg_smul,one_smul,add_neg_cancel]

def rotate (a : G) (v : φ.GNS) := φ.gnsStarAlgHom (u a) (op φ ht (u a⁻¹) v)

def direction (v : Vec φ (m+m)) (i : Fin (m+m)) :=
  op φ ht (u (doubled q (FreeGroup.of i))⁻¹) (signed v.ofLp i)

def tangent (v : Vec φ (m+m)) (w : List (Fin (m+m))) :=
  op φ ht (u (g q w)⁻¹) (JacobianSecant.diff φ ht (cart q u) (cart q u) (poly w) v)

theorem one (x : φ.GNS) : op φ ht (1:A) x = x := by
  revert x
  refine RightAction.induction φ (isClosed_eq (by fun_prop) continuous_id) ?_
  intro b
  rw [op_embed,mul_one]

include hu in
theorem product (v : Vec φ (m+m)) (i : Fin (m+m)) (w : List (Fin (m+m))) :
    tangent φ ht q u v (i :: w) = direction φ ht q u v i +
      rotate φ ht u (doubled q (FreeGroup.of i)) (tangent φ ht q u v w) := by
  rw [tangent,poly,JacobianSecant.diff,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    evaluate q u hu,value q u hu,derivative,map_add,add_comm,cons,mul_inv_rev,map_mul,op_mul]
  let a := doubled q (FreeGroup.of i)
  let x := JacobianSecant.diff φ ht (cart q u) (cart q u) (poly w) v
  change op φ ht (u a⁻¹) (op φ ht (u (g q w)⁻¹) (op φ ht (u (g q w)) (signed v.ofLp i))) +
    op φ ht (u a⁻¹) (op φ ht (u (g q w)⁻¹) (φ.gnsStarAlgHom (u a) x)) = _
  have e (y : φ.GNS) : op φ ht (u (g q w)⁻¹) (op φ ht (u (g q w)) y) = y := by
    rw [← ContinuousLinearMap.mul_apply,← op_mul,← map_mul,mul_inv_cancel,map_one,one]
  rw [e,RightAction.commute,RightAction.commute]
  rfl

theorem at_relation (v : Vec φ (m+m)) (w : List (Fin (m+m))) (hw : doubled q (word w) = 1) :
    JacobianSecant.diff φ ht (cart q u) (cart q u) (relation w) v = tangent φ ht q u v w := by
  rw [relation,JacobianSecant.diff,ContinuousLinearMap.add_apply,JacobianSecant.diff,
    ContinuousLinearMap.zero_apply,add_zero,tangent,g,hw,inv_one,map_one,one]

end
end Microstates.GroupWords
