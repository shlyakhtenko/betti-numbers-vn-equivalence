import Microstates.GaussianSum

namespace Microstates.GaussianStep
open MeasureTheory ProbabilityTheory Real LogMoment
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def obs (N : ℕ) (p : ℝ) (x z : E) := p • x + (N:ℝ)⁻¹ • (√p • z)

theorem shift {N : ℕ} (hn : 0 < N) {d : ℝ} (hd : 0 ≤ d) (x b z : E) :
    obs N d b (z + ((N:ℝ) * √d) • (x-b)) = obs N d x z := by
  have h : (N:ℝ) ≠ 0 := by positivity
  have e : (N:ℝ)⁻¹ * (√d * ((N:ℝ) * √d)) = d := by
    rw [mul_left_comm (√d),← mul_assoc,inv_mul_cancel₀ h,one_mul,mul_self_sqrt hd]
  rw [obs,obs,smul_add,smul_add,smul_smul (√d) ((N:ℝ)*√d),smul_smul _ (√d * _),e,
    smul_sub]
  abel

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {B : ℝ}

def back (N : ℕ) (d : ℝ) (b : E → E) (f : E → ℝ) :=
  LogKernel.step (stdGaussian E) (fun z : E × E => f (z.1 + obs N d (b z.1) z.2))

theorem test (N : ℕ) (d : ℝ) {b : E → E} (hb : Measurable b) (hf : Test f B) :
    Test (back N d b f) B :=
  LogKernel.test _ (hf.comp (g := fun z : E × E => z.1 + obs N d (b z.1) z.2)
    (by unfold obs; fun_prop))

theorem cost {N : ℕ} (hn : 0 < N) {d : ℝ} (hd : 0 ≤ d) (b : E → E)
    (hf : Test f B) (x y : E) :
    (∫ z, f (y + obs N d x z) ∂stdGaussian E) ≤
      back N d b f y + (N:ℝ)^2 * d * ‖x - b y‖^2 / 2 := by
  have h := GaussianCost.translate
    (hf.comp (g := fun z => y + obs N d (b y) z) (by unfold obs; fun_prop))
    (((N:ℝ) * √d) • (x-b y))
  simp only [shift hn hd,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,sq_sqrt hd] at h
  exact h

theorem sum {p d : ℝ} (hp : 0 ≤ p) (hd : 0 ≤ d) (N : ℕ) (x : E) (hf : Test f B) :
    (∫ z, f (obs N (p+d) x z) ∂stdGaussian E) =
      ∫ z, ∫ w, f (obs N p x z + obs N d x w) ∂stdGaussian E ∂stdGaussian E := by
  let g := fun z : E => f ((p+d) • x + (N:ℝ)⁻¹ • z)
  have hg : Test g B := hf.comp (g := fun z : E => (p+d) • x + (N:ℝ)⁻¹ • z) (by fun_prop)
  have h := congrArg (fun μ : Measure E => ∫ z, g z ∂μ) (GaussianSum.law (E := E) hp hd)
  dsimp only at h
  rw [integral_map (GaussianSum.measurable p d).aemeasurable hg.1.aestronglyMeasurable,
    integral_map (by fun_prop) hg.1.aestronglyMeasurable,
    integral_prod _ (hg.comp (GaussianSum.measurable p d)).integrable] at h
  simp only [g,GaussianSum.combine,smul_add,add_smul] at h
  simp only [obs,add_smul]
  rw [← h]
  apply integral_congr_ae
  filter_upwards with z
  apply integral_congr_ae
  filter_upwards with w
  rw [add_add_add_comm (p • x) (d • x)]

end
end Microstates.GaussianStep
