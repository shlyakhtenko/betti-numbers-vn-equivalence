import Microstates.SmallBall

namespace Microstates.LogMoment
open Real MeasureTheory
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} {B : ℝ}

def Test (f : Ω → ℝ) (B : ℝ) : Prop := Measurable f ∧ ∀ x, f x ∈ Set.Icc 0 B

theorem Test.comp (h : Test f B) {E : Type*} [MeasurableSpace E] {g : E → Ω} (hg : Measurable g) :
    Test (fun x => f (g x)) B := ⟨h.1.comp hg, fun x => h.2 (g x)⟩

theorem Test.integrable (h : Test f B) : Integrable f μ := by
  apply Integrable.of_bound h.1.aestronglyMeasurable B
  exact ae_of_all _ fun x => by rw [Real.norm_of_nonneg (h.2 x).1]; exact (h.2 x).2

theorem Test.exponential (h : Test f B) : Test (fun x => exp (f x)) (exp B) :=
  ⟨h.1.exp,fun x => ⟨(exp_pos _).le,exp_le_exp.mpr (h.2 x).2⟩⟩

theorem Test.bounds (h : Test f B) :
    (∫ x, exp (f x) ∂μ) ∈ Set.Icc 1 (exp B) := by
  constructor
  · simpa using integral_mono (integrable_const (μ := μ) (1 : ℝ)) h.exponential.integrable
      (fun x => one_le_exp_iff.mpr (h.2 x).1)
  · simpa using integral_mono h.exponential.integrable (integrable_const (μ := μ) (exp B))
      (fun x => (h.exponential.2 x).2)

theorem jensen (hi : Integrable f μ) (hp : 0 < ∫ x, exp (f x) ∂μ) :
    (∫ x, f x ∂μ) ≤ log (∫ x, exp (f x) ∂μ) := by
  let z := ∫ x, exp (f x) ∂μ
  have he : Integrable (fun x => exp (f x)) μ := by
    by_contra h
    exact hp.ne' (integral_undef h)
  have h := integral_mono ((hi.sub (integrable_const (log z))).add (integrable_const (1 : ℝ)))
    (he.div_const z) (fun x => show f x - log z + 1 ≤ exp (f x) / z by
      simpa only [exp_sub,exp_log (show 0 < z from hp)] using add_one_le_exp (f x - log z))
  simp only [Pi.add_apply,Pi.sub_apply] at h
  have hi' : Integrable (fun x => f x - log z) μ := hi.sub (integrable_const _)
  rw [integral_add hi' (integrable_const (1:ℝ)),
    integral_sub hi (integrable_const (log z)),integral_div] at h
  simp only [integral_const,probReal_univ,one_smul] at h
  change (∫ x, f x ∂μ) - log z + 1 ≤ z / z at h
  rw [div_self hp.ne'] at h
  change (∫ x, f x ∂μ) ≤ log z
  linarith

end
end Microstates.LogMoment
