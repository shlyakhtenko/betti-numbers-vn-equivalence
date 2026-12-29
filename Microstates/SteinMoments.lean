import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.MGFAnalytic

namespace Microstates.SteinMoments
open MeasureTheory ProbabilityTheory
noncomputable section

def D (n : ℕ) := iteratedDeriv n (mgf id (gaussianReal 0 1))

theorem step (n : ℕ) (t : ℝ) : HasDerivAt (D n) (D (n+1) t) t := by
  have ht : t ∈ interior (integrableExpSet id (gaussianReal 0 1)) := by simp
  unfold D
  rw [iteratedDeriv_mgf ht (n+1)]
  exact hasDerivAt_iteratedDeriv_mgf ht n

theorem first (t : ℝ) : D 1 t = t * D 0 t := by
  have h : D 0 = fun x : ℝ => Real.exp (x^2/2) := by
    simp [D,mgf_id_gaussianReal]
  have hd := step 0 t
  rw [h] at hd ⊢
  have he := (((hasDerivAt_id' t).pow 2).div_const 2).exp
  exact (hd.unique he).trans (by simp only [Pi.pow_apply]; ring)

theorem recurrence (n : ℕ) (t : ℝ) :
    D (n+2) t = ((n:ℝ)+1) * D n t + t * D (n+1) t := by
  induction n generalizing t with
  | zero =>
    have h := step 1 t
    rw [show D 1 = fun x => x * D 0 x from funext first] at h
    exact (h.unique ((hasDerivAt_id' t).mul (step 0 t))).trans (by norm_num)
  | succ n ih =>
    have h := step (n+2) t
    rw [show D (n+2) = fun x => ((n:ℝ)+1) * D n x + x * D (n+1) x from funext ih] at h
    have hd := ((step n t).const_mul ((n:ℝ)+1)).add ((hasDerivAt_id' t).mul (step (n+1) t))
    exact (h.unique hd).trans (by push_cast; ring)

theorem moment (n : ℕ) : D n 0 = ∫ x : ℝ, x^n ∂gaussianReal 0 1 :=
  iteratedDeriv_mgf_zero (X := id) (μ := gaussianReal 0 1) (by simp) n

theorem identity (n : ℕ) : (∫ x : ℝ, x^(n+1) ∂gaussianReal 0 1) =
    (n:ℝ) * ∫ x : ℝ, x^(n-1) ∂gaussianReal 0 1 := by
  rw [← moment, ← moment]
  cases n with
  | zero => simp [first]
  | succ n => simpa using recurrence n 0

end
end Microstates.SteinMoments
