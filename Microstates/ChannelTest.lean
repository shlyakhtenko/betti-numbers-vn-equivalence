import Microstates.GaussianChain
import Microstates.Clouds

namespace Microstates.ChannelTest
open Real GaussianChain GaussianStep MeasureTheory ProbabilityTheory LogMoment Metric
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {N : ℕ} {p a C : ℝ} {s : Finset E} {U : Set E}

def terminal (s : Finset E) (p a : ℝ) (x y : E) :=
  (ball x a).indicator (fun _ => log s.card) (p⁻¹ • y)

omit [FiniteDimensional ℝ E] in
theorem test (hs : s.Nonempty) (x : E) :
    Test (terminal s p a x) (log s.card) := by
  have hl := log_nonneg (show 1 ≤ (s.card : ℝ) by exact_mod_cast hs.card_pos)
  refine ⟨(measurable_const.indicator measurableSet_ball).comp
    (show Measurable (fun y : E => p⁻¹ • y) by fun_prop),?_⟩
  intro y
  by_cases h : p⁻¹ • y ∈ ball x a <;> simp [terminal,h,hl]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem budget (hs : s.Nonempty) (hw : Clouds.Packs a U s) (p : ℝ) (y : E) :
    ∑ x ∈ s, exp (terminal s p a x y) ≤ 2 * s.card := by
  classical
  obtain ⟨i,hi,he⟩ : ∃ i ∈ s, ∀ j ∈ s, j ≠ i → p⁻¹ • y ∉ ball j a := by
    by_cases h : ∃ i ∈ s, p⁻¹ • y ∈ ball i a
    · obtain ⟨i,hi,h⟩ := h
      exact ⟨i,hi,fun j hj hji hj' => Set.disjoint_left.mp (hw.2 hj hi hji) hj' h⟩
    push Not at h
    obtain ⟨i,hi⟩ := hs
    exact ⟨i,hi,fun j hj _ => h j hj⟩
  have hp : 0 < (s.card:ℝ) := by exact_mod_cast hs.card_pos
  calc
    _ ≤ ∑ j ∈ s, ((if i = j then (s.card:ℝ) else 0) + 1) := by
      refine Finset.sum_le_sum fun j hj => ?_
      by_cases h : j = i
      · subst j
        by_cases h : p⁻¹ • y ∈ ball i a <;> simp [terminal,h,exp_log hp,hp.le]
      · simp [terminal,he j hj h,Ne.symm h]
    _ = _ := by rw [Finset.sum_add_distrib]; simp [hi]; ring

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem decode (hp : 0 < p) (s : Finset E) (x z : E) :
    terminal s p a x (obs N p x z) =
      {w : E | ‖(N:ℝ)⁻¹ • w‖ < √p * a}.indicator (fun _ => log s.card) z := by
  have hr := sqrt_pos.mpr hp
  have e : p⁻¹ • obs N p x z - x = (√p)⁻¹ • ((N:ℝ)⁻¹ • z) := by
    rw [obs,smul_add,inv_smul_smul₀ hp.ne',add_sub_cancel_left,smul_comm (N:ℝ)⁻¹,
      smul_smul p⁻¹,show p⁻¹ * √p = (√p)⁻¹ by
        field_simp
        exact sq_sqrt hp.le]
  have h : p⁻¹ • obs N p x z ∈ ball x a ↔ ‖(N:ℝ)⁻¹ • z‖ < √p * a := by
    rw [mem_ball,dist_eq_norm,e,norm_smul,norm_inv,Real.norm_of_nonneg hr.le,
      inv_mul_lt_iff₀ hr]
  simp only [terminal,Set.indicator,Set.mem_setOf_eq,h]

theorem bound (hp : 0 < p) (hs : s.Nonempty) (hw : Clouds.Packs a U s)
    (h : Bound N p s C) :
    (stdGaussian E).real {w : E | ‖(N:ℝ)⁻¹ • w‖ < √p * a} * log s.card ≤
      log 2 + (N:ℝ)^2 * C := by
  obtain ⟨x,hx,he⟩ := h (terminal s p a) _ (fun x _ => test hs x) (budget hs hw p)
  simp_rw [decode hp] at he
  rw [integral_indicator (by measurability),setIntegral_const,smul_eq_mul] at he
  exact he

end
end Microstates.ChannelTest
