import Microstates.LogMoment

namespace Microstates.LogKernel
open MeasureTheory Real LogMoment
noncomputable section
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure E) [IsProbabilityMeasure ν]
    {B : ℝ} {f : Ω × E → ℝ}

def step (f : Ω × E → ℝ) (x : Ω) := log (∫ y, exp (f (x,y)) ∂ν)

theorem fiber (hf : Test f B) (x : Ω) : Test (fun y => f (x,y)) B :=
  hf.comp (g := fun y => (x,y)) (by fun_prop)

theorem test (hf : Test f B) : Test (step ν f) B := by
  constructor
  · exact (hf.exponential.1.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable.log
  intro x
  have h := (fiber hf x).bounds (μ := ν)
  exact ⟨log_nonneg h.1,(log_le_iff_le_exp (zero_lt_one.trans_le h.1)).mpr h.2⟩

theorem tower (hf : Test f B) :
    (∫ x, exp (step ν f x) ∂μ) = ∫ p, exp (f p) ∂μ.prod ν := by
  rw [integral_prod _ hf.exponential.integrable]
  exact integral_congr_ae (ae_of_all _ fun x =>
    exp_log (zero_lt_one.trans_le ((fiber hf x).bounds (μ := ν)).1))

theorem average (hf : Test f B) :
    (∫ x, step ν f x ∂μ) ≤ log (∫ p, exp (f p) ∂μ.prod ν) := by
  rw [← tower μ ν hf]
  exact jensen (test ν hf).integrable (zero_lt_one.trans_le (test ν hf).bounds.1)

theorem compare {g : Ω × E → ℝ} {C : ℝ} (hf : Test f B) (hg : Test g B)
    (h : ∀ x, (∫ y, g (x,y) ∂ν) ≤ step ν f x + C) :
    (∫ p, g p ∂μ.prod ν) ≤ log (∫ p, exp (f p) ∂μ.prod ν) + C := by
  rw [integral_prod _ hg.integrable]
  have hi := (test ν hf).integrable (μ := μ)
  refine (integral_mono (hg.integrable (μ := μ.prod ν)).integral_prod_left
    (hi.add (integrable_const C)) h).trans ?_
  simp only [Pi.add_apply,integral_add hi (integrable_const C),integral_const,
    probReal_univ,one_smul]
  exact add_le_add_left (average μ ν hf) _

end
end Microstates.LogKernel
