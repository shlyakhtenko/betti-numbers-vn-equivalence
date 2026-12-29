import Microstates.EdgeMoments
import Microstates.WickMoments

namespace Microstates.EdgeTrace
open CutJet CutCovariance EdgeShift EdgeMoments WickChain CStarAbsorption
noncomputable section
variable {A : Type} [CStarAlgebra A] {p q : A} {τ : A →ₗ[ℂ] ℂ}
    {B : Set A} {s : ℕ → A} {c : ℂ}

def localTrace (τ : A →ₗ[ℂ] ℂ) (v : A) : A →ₗ[ℂ] ℂ :=
  (τ v)⁻¹ • (τ.comp (LinearMap.mul ℂ A v))

theorem integral (h : Pair p q) (tr : ∀ a b, τ (a*b) = τ (b*a))
    (hp : p ∈ B) (hq : q ∈ B) (L : Law τ B s (scalar τ))
    (cp : c*c*τ p = 1) (cq : c*c*τ q = 1) {v : A} (hv : v = p ∨ v = q)
    (f : Polynomial ℂ) :
    τ (v * Polynomial.aeval (c • edge p q (s 0)) f) =
      τ v * ∫ x : ℝ, f.eval (x : ℂ) ∂semicircleMeasure := by
  have ne : τ v ≠ 0 := by
    have z : c*c*τ v = 1 := by rcases hv with rfl | rfl <;> assumption
    exact right_ne_zero_of_mul_eq_one z
  have norm : localTrace τ v 1 = 1 := by
    change (τ v)⁻¹ * τ (v*1) = 1
    rw [mul_one,inv_mul_cancel₀ ne]
  have law : Standard (localTrace τ v) (c • edge p q (s 0)) := by
    intro k
    have m : v ∈ B := by rcases hv with rfl | rfl <;> assumption
    have e : v*(p+q) = v := by
      rcases hv with rfl | rfl
      · rw [mul_add,h.pp,h.pq,add_zero]
      · rw [mul_add,h.qp,h.qq,zero_add]
    have a := higher h tr hp hq L cp cq k (.base m)
    rw [tr _ v,← mul_assoc,e] at a
    change (τ v)⁻¹ * τ (v * wick _ _) = 0
    rw [a]
    simp [EdgeWick.test]
  rw [← WickMoments.integral norm law f]
  exact (mul_inv_cancel_left₀ ne _).symm

end
end Microstates.EdgeTrace
