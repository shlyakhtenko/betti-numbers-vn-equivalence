import Microstates.SteinMoments
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

namespace Microstates.SteinPolynomial
open MeasureTheory ProbabilityTheory Polynomial
noncomputable section
local notation "γ" => (gaussianReal 0 1)

theorem power (n : ℕ) : Integrable (fun x : ℝ => (x : ℂ)^n) γ := by
  have hr : Integrable (fun x : ℝ => x^n) γ :=
    integrable_pow_of_mem_interior_integrableExpSet (X := id) (by simp) n
  simpa only [Complex.ofReal_pow] using (show Integrable (fun x : ℝ => ((x^n:ℝ):ℂ)) γ from hr.ofReal)

theorem times (z x : ℂ) (n : ℕ) : x * (z*x^n) = z*x^(n+1) := by ring

theorem identity (p : Polynomial ℂ) :
    Integrable (fun x : ℝ => (x:ℂ) * p.eval (x:ℂ)) γ ∧
    Integrable (fun x : ℝ => (derivative p).eval (x:ℂ)) γ ∧
    (∫ x : ℝ, (x:ℂ) * p.eval (x:ℂ) ∂γ) =
      ∫ x : ℝ, (derivative p).eval (x:ℂ) ∂γ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, eval_add, mul_add]
    exact ⟨hp.1.add hq.1, hp.2.1.add hq.2.1, by
      rw [integral_add hp.1 hq.1,integral_add hp.2.1 hq.2.1,hp.2.2,hq.2.2]⟩
  | monomial n z =>
    simp only [derivative_monomial,eval_monomial,times z]
    refine ⟨(power _).const_mul _, (power _).const_mul _,?_⟩
    simp_rw [integral_const_mul,← Complex.ofReal_pow,integral_complex_ofReal,
      SteinMoments.identity n,Complex.ofReal_mul,Complex.ofReal_natCast]
    ring

end
end Microstates.SteinPolynomial
