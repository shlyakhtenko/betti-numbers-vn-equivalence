import Microstates.JacobianAction
import Microstates.Blocks

namespace Microstates.JacobianSecant
open scoped ComplexOrder
open JacobianAction TracialAction
noncomputable section
inductive Expr (n : ℕ)
  | atom (i : Fin n)
  | scalar (a : ℂ)
  | add (p q : Expr n)
  | mul (p q : Expr n)

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : A →ₚ[ℂ] ℂ) (ht : ∀ a b, φ (a*b) = φ (b*a)) {n : ℕ}
    (X Y : Fin n → A)

abbrev Vec (φ : A →ₚ[ℂ] ℂ) (m : ℕ) := PiLp 2 (fun _ : Fin m => φ.GNS)

def lift : Vec φ n := WithLp.toLp 2 (fun i => embed φ (X i))

def eval : Expr n → A
  | .atom i => X i
  | .scalar a => a • (1 : A)
  | .add p q => eval p + eval q
  | .mul p q => eval p * eval q

def diff (ht : ∀ a b, φ (a*b) = φ (b*a)) (X Y : Fin n → A) :
    Expr n → (Vec φ n →L[ℂ] φ.GNS)
  | .atom i => PiLp.proj 2 _ i
  | .scalar _ => 0
  | .add p q => diff ht X Y p + diff ht X Y q
  | .mul p q => (L φ (eval X p)).comp (diff ht X Y q) +
      (R φ ht (eval Y q)).comp (diff ht X Y p)

theorem difference (p : Expr n) :
    diff φ ht X Y p (lift φ X - lift φ Y) = embed φ (eval X p - eval Y p) := by
  induction p with
  | atom i => rw [eval,eval,map_sub,map_sub]; rfl
  | scalar a => simp [diff,eval]
  | add p q hp hq =>
    rw [diff,ContinuousLinearMap.add_apply,hp,hq,← map_add,eval,eval]
    congr 1
    abel
  | mul p q hp hq =>
    rw [diff,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply,hp,hq,JacobianAction.left,JacobianAction.right,
      ← map_add,eval,eval,mul_sub,sub_mul]
    congr 1
    abel

omit [PartialOrder A] [StarOrderedRing A] in
theorem smooth_eval {x : ℂ → Fin n → A} (h : ∀ i, ContDiff ℂ 1 (fun z => x z i))
    (p : Expr n) : ContDiff ℂ 1 (fun z => eval (x z) p) := by
  induction p with
  | atom i => exact h i
  | scalar _ => exact contDiff_const
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

theorem smooth {x y : ℂ → Fin n → A} (hx : ∀ i, ContDiff ℂ 1 (fun z => x z i))
    (hy : ∀ i, ContDiff ℂ 1 (fun z => y z i)) (p : Expr n) :
    ContDiff ℂ 1 (fun z => diff φ ht (x z) (y z) p) := by
  induction p with
  | atom _ | scalar _ => simp only [diff]; exact contDiff_const
  | add _ _ a b => simp only [diff]; exact a.add b
  | mul p q a b =>
    simp only [diff]
    exact (((L φ).contDiff.comp (smooth_eval hx p)).clm_comp b).add
      (((R φ ht).contDiff.comp (smooth_eval hy q)).clm_comp a)

end
end Microstates.JacobianSecant
