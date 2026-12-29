import Microstates.FrameMatrix
import Mathlib.Analysis.Complex.Basic

namespace Microstates.CornerChart
variable {A B C : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B] [Ring C] [StarRing C] [Algebra ℂ C]

structure Chart (B A : Type*) [Ring B] [StarRing B] [Algebra ℂ B]
    [Ring A] [StarRing A] [Algebra ℂ A] (p : A) where
  inc : B →ₗ[ℂ] A
  read : A →ₗ[ℂ] B
  left : ∀ b, read (inc b) = b
  right : ∀ a, inc (read a) = p*a*p
  unit : inc 1 = p
  mul : ∀ a b, inc (a*b) = inc a * inc b
  adj : ∀ a, inc (star a) = star (inc a)

variable {p q : A} (D : Chart B A p)

theorem faithful : Function.Injective D.inc := Function.LeftInverse.injective D.left

theorem support (b : B) : p*D.inc b = D.inc b ∧ D.inc b*p = D.inc b := by
  have h : D.inc 1 * D.inc b = D.inc b ∧ D.inc b * D.inc 1 = D.inc b := by
    simp only [← D.mul,one_mul,mul_one,and_self]
  rwa [D.unit] at h

include D in
theorem symm : star p = p := by rw [← D.unit,← D.adj,star_one]

def transport (e : A ≃⋆ₐ[ℂ] C) : Chart B C (e p) where
  inc := e.toAlgEquiv.toLinearMap.comp D.inc
  read := D.read.comp e.symm.toAlgEquiv.toLinearMap
  left b := by change D.read (e.symm (e (D.inc b))) = b; rw [e.symm_apply_apply,D.left]
  right a := by
    change e (D.inc (D.read (e.symm a))) = _
    rw [D.right,map_mul,map_mul,e.apply_symm_apply]
  unit := by change e (D.inc 1) = _; rw [D.unit]
  mul a b := by change e (D.inc (a*b)) = e _ * e _; rw [D.mul,map_mul]
  adj a := by change e (D.inc (star a)) = star (e _); rw [D.adj,map_star]

end Microstates.CornerChart
