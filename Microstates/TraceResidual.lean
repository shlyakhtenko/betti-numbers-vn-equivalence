import Microstates.TraceDomination

namespace Microstates.TraceResidual
open TraceDomination
open scoped ComplexOrder
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {τ σ : A →ₗ[ℂ] ℂ}

theorem split (ht : Law τ) (hs : Law σ)
    (bound : ∃ c : ℝ, 0 < c ∧ ∀ x : A, 0 ≤ x → (σ x).re ≤ c*(τ x).re) :
    ∃ a : ℝ, 0 < a ∧ ∃ ρ : A →ₗ[ℂ] ℂ, Law ρ ∧ τ = (a : ℂ) • σ + ρ := by
  obtain ⟨c,hc,h⟩ := bound
  let a := 1 / (2*c)
  have ha : 0 < a := by unfold a; positivity
  let ρ := τ - (a : ℂ) • σ
  refine ⟨a,ha,ρ,⟨?_,?_⟩,by unfold ρ; abel⟩
  · intro x y
    change τ (x*y) - (a : ℂ)*σ (x*y) = τ (y*x) - (a : ℂ)*σ (y*x)
    rw [ht.cycle,hs.cycle]
  intro x hx
  change 0 < (τ (star x*x) - (a : ℂ)*σ (star x*x)).re
  rw [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,sub_pos,show a = 1/(2*c) by rfl,div_mul_eq_mul_div,one_mul]
  have hpos : 0 < 2*c := by positivity
  rw [div_lt_iff₀ hpos]
  have h₁ := h (star x*x) (star_mul_self_nonneg x)
  have h₂ := mul_pos hc (ht.strict x hx)
  linarith

end Microstates.TraceResidual
