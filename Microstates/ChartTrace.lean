import Microstates.CornerChart

namespace Microstates.ChartTrace
open CornerChart
variable {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B] {r : A} (D : Chart B A r)
    (τ : A →ₗ[ℂ] ℂ)

theorem cyclicity (h : ∀ x y, τ (x*y) = τ (y*x)) (a b : B) :
    (τ.comp D.inc) (a*b) = (τ.comp D.inc) (b*a) := by
  simp only [LinearMap.comp_apply,D.mul]
  exact h _ _

theorem positive (h : ∀ x, x ≠ 0 → 0 < (τ (star x*x)).re)
    (a : B) (ha : a ≠ 0) : 0 < ((τ.comp D.inc) (star a*a)).re := by
  have hn : D.inc a ≠ 0 := fun e => ha (faithful D (e.trans D.inc.map_zero.symm))
  simp only [LinearMap.comp_apply,D.mul,D.adj]
  exact h _ hn

end Microstates.ChartTrace
