import Microstates.SplitExp

namespace Microstates.SplitTrace
open NormedSpace SplitExp
noncomputable section
variable {A : Type*} [CStarAlgebra A] (τ : A →L[ℂ] ℂ)
    (ht : ∀ a b, τ (a*b) = τ (b*a))

include ht

theorem cancel (a b c x : A) (ha : a ∈ unitary A) (hb : b ∈ unitary A) (hc : c ∈ unitary A) :
    τ (star (a*b*c) * (a*(x*b-b*x)*c)) = 0 := by
  have e : star (a*b*c) * (a*(x*b-b*x)*c) = star c * (star b*(x*b-b*x)) * c := by
    simp only [star_mul,mul_assoc]
    rw [← mul_assoc (star a) a,(Unitary.mem_iff.mp ha).1,one_mul]
  rw [e,ht,← mul_assoc c,(Unitary.mem_iff.mp hc).2,one_mul,mul_sub,← mul_assoc (star b) b,
    (Unitary.mem_iff.mp hb).1,one_mul,map_sub,ht (star b),mul_assoc x,
    (Unitary.mem_iff.mp hb).2,mul_one,sub_self]

theorem speedTrace {x y : A} (hx : x ∈ skewAdjoint A) (hy : y ∈ skewAdjoint A)
    (t : ℝ) (h : t ∈ Set.Icc (0:ℝ) 1) :
    ‖τ (D x y t)‖ ≤ ‖τ‖ * (2 * (‖x‖ * ‖y‖))^2 := by
  have e : τ (star (F x y t) * D x y t) = 0 :=
    cancel τ ht _ _ _ _ (unit hx t) (unit hy t) (unit (neg_mem (add_mem hx hy)) t)
  have eq : τ (D x y t) = τ (star (1 - F x y t) * D x y t) := by
    rw [star_sub,star_one,sub_mul,one_mul,map_sub,e,sub_zero]
  rw [eq,sq]
  refine (τ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) (norm_nonneg _))
  rw [norm_star,norm_sub_rev]
  exact mul_le_mul (quadratic hx hy h) (speed hx hy t h) (norm_nonneg _) (by positivity)

theorem quartic {x y : A} (hx : x ∈ skewAdjoint A) (hy : y ∈ skewAdjoint A) :
    ‖τ (exp x * exp y * exp (-(x+y))) - τ 1‖ ≤ ‖τ‖ * (2 * (‖x‖ * ‖y‖))^2 := by
  have hd (t : ℝ) : HasDerivAt (fun s => τ (F x y s)) (τ (D x y t)) t :=
    (τ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (SplitExp.deriv x y t)
  have h := move _ _ _ hd (speedTrace τ ht hx hy) (Set.right_mem_Icc.mpr zero_le_one)
  simpa [F,U] using h

end
end Microstates.SplitTrace
