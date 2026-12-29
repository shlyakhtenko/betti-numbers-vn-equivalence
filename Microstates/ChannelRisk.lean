import Microstates.GaussianChain

namespace Microstates.ChannelRisk
open MeasureTheory ProbabilityTheory Real GaussianChain GaussianStep
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} {s : Finset E} {p d R C : ℝ}

def estimate (p : ℝ) (P : E → E) (y : E) :=
  p⁻¹ • y - (√p)⁻¹ • P (p⁻¹ • y)

def loss (p : ℝ) (P : E → E) (x z : E) := ‖P (x + (√p)⁻¹ • z) - z‖^2

theorem identity (hp : 0 < p) (P : E → E) (x z : E) :
    risk N p (estimate p P) x z = p⁻¹ * loss p P x ((N:ℝ)⁻¹ • z) := by
  have hr := sqrt_pos.mpr hp
  have e : p⁻¹ • obs N p x z = x + (√p)⁻¹ • ((N:ℝ)⁻¹ • z) := by
    rw [obs,smul_add,inv_smul_smul₀ hp.ne',smul_comm (N:ℝ)⁻¹,
      smul_smul p⁻¹,show p⁻¹ * √p = (√p)⁻¹ by
        field_simp
        exact sq_sqrt hp.le]
  rw [risk,estimate,e,loss]
  generalize P _ = y
  rw [show x - (x + (√p)⁻¹ • ((N:ℝ)⁻¹ • z) - (√p)⁻¹ • y) =
    (√p)⁻¹ • (y - (N:ℝ)⁻¹ • z) by rw [smul_sub]; abel,
    norm_smul,mul_pow,norm_inv,Real.norm_of_nonneg hr.le,inv_pow,sq_sqrt hp.le]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem initial (hn : 0 < N) (hs : s.Nonempty) (hR : ∀ x ∈ s, ‖x‖^2 ≤ R) :
    Bound N 1 s (R/2) := by
  simpa only [zero_add,one_mul] using
    (advance hn le_rfl (zero_le_one' ℝ) (start N hs) (b := fun _ => 0) measurable_const
      (R := R) (fun x hx => by
        simp only [risk,sub_zero,integral_const,probReal_univ,one_smul]
        exact ⟨integrable_const _,hR x hx⟩))

theorem step (hn : 0 < N) (hp : 0 < p) (hd : 0 ≤ d) (h : Bound N p s C)
    {P : E → E} (hP : Measurable P)
    (hr : ∀ x ∈ s, Integrable (loss p P x) (SmallBall.scaledGaussian E N) ∧
      (∫ z, loss p P x z ∂SmallBall.scaledGaussian E N) ≤ R) :
    Bound N (p+d) s (C + (d/p)*R/2) := by
  rw [show (d/p)*R = d*(p⁻¹ * R) by ring]
  refine advance hn hp.le hd h (b := estimate p P) (by unfold estimate; fun_prop) ?_
  intro x hx
  have hm : Measurable (loss p P x) := by unfold loss; fun_prop
  have hm' : Measurable (fun z : E => (N:ℝ)⁻¹ • z) := by fun_prop
  obtain ⟨hi,he⟩ := hr x hx
  unfold SmallBall.scaledGaussian at hi he
  rw [integrable_map_measure hm.aestronglyMeasurable hm'.aemeasurable] at hi
  rw [integral_map hm'.aemeasurable hm.aestronglyMeasurable] at he
  simp_rw [show risk N p (estimate p P) x = _ from funext (identity (N := N) hp P x)]
  exact ⟨hi.const_mul _,by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left he (by positivity)⟩

end
end Microstates.ChannelRisk
