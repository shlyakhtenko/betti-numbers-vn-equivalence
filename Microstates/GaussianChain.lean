import Microstates.GaussianStep

namespace Microstates.GaussianChain
open MeasureTheory ProbabilityTheory Real LogMoment GaussianStep
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {N : ℕ} {p d B C : ℝ} {s : Finset E}

def risk (N : ℕ) (p : ℝ) (b : E → E) (x z : E) := ‖x - b (obs N p x z)‖^2

def Bound (N : ℕ) (p : ℝ) (s : Finset E) (C : ℝ) : Prop :=
  ∀ (f : E → E → ℝ) (B : ℝ), (∀ x ∈ s, Test (f x) B) →
    (∀ y, ∑ x ∈ s, exp (f x y) ≤ 2 * s.card) →
    ∃ x ∈ s, (∫ z, f x (obs N p x z) ∂stdGaussian E) ≤ log 2 + (N:ℝ)^2 * C

theorem start (N : ℕ) (hs : s.Nonempty) : Bound N 0 s 0 := by
  intro f B hf he
  have h : ∃ x ∈ s, exp (f x 0) ≤ 2 := by
    by_contra! hn
    have hlt := Finset.sum_lt_sum_of_nonempty hs hn
    simp only [Finset.sum_const,nsmul_eq_mul] at hlt
    linarith [he 0]
  obtain ⟨x,hx,hl⟩ := h
  exact ⟨x,hx,by simpa [obs] using (le_log_iff_exp_le (by norm_num : (0:ℝ) < 2)).mpr hl⟩

theorem preserve (N : ℕ) (d : ℝ) (b : E → E) {f : E → E → ℝ}
    (hf : ∀ x ∈ s, Test (f x) B) (he : ∀ y, ∑ x ∈ s, exp (f x y) ≤ 2 * s.card) (y : E) :
    ∑ x ∈ s, exp (back N d b (f x) y) ≤ 2 * s.card := by
  let g := fun z => y + obs N d (b y) z
  have hg : Measurable g := by unfold g obs; fun_prop
  have hi (x) (hx : x ∈ s) := ((hf x hx).comp hg).exponential.integrable (μ := stdGaussian E)
  calc
    _ = ∑ x ∈ s, ∫ z, exp (f x (g z)) ∂stdGaussian E := by
      refine Finset.sum_congr rfl fun x hx => ?_
      exact exp_log (zero_lt_one.trans_le (((hf x hx).comp hg).bounds (μ := stdGaussian E)).1)
    _ ≤ _ := by
      rw [← integral_finsetSum _ hi]
      simpa using integral_mono (integrable_finsetSum _ hi) (integrable_const (2 * (s.card:ℝ)))
        (fun z => he (g z))

theorem advance (hn : 0 < N) (hp : 0 ≤ p) (hd : 0 ≤ d) (h : Bound N p s C)
    {b : E → E} (hb : Measurable b) {R : ℝ}
    (hr : ∀ x ∈ s, Integrable (risk N p b x) (stdGaussian E) ∧
      (∫ z, risk N p b x z ∂stdGaussian E) ≤ R) :
    Bound N (p+d) s (C + d*R/2) := by
  intro f B hf he
  obtain ⟨x,hx,hx'⟩ := h (fun x => back N d b (f x)) B
    (fun x hx => test N d hb (hf x hx)) (preserve N d b hf he)
  refine ⟨x,hx,?_⟩
  rw [GaussianStep.sum hp hd N x (hf x hx)]
  have hi := ((test N d hb (hf x hx)).comp (g := obs N p x) (by unfold obs; fun_prop)).integrable
    (μ := stdGaussian E)
  have hj := ((hf x hx).comp (g := fun z : E × E => obs N p x z.1 + obs N d x z.2)
    (by unfold obs; fun_prop)).integrable (μ := (stdGaussian E).prod (stdGaussian E))
  have hk := ((hr x hx).1.const_mul ((N:ℝ)^2 * d)).div_const 2
  refine (integral_mono hj.integral_prod_left (hi.add hk)
    (fun z => cost hn hd b (hf x hx) x (obs N p x z))).trans ?_
  rw [integral_add' hi hk,integral_div,integral_const_mul]
  linarith only [hx',mul_le_mul_of_nonneg_left (hr x hx).2
    (show 0 ≤ (N:ℝ)^2 * d by positivity)]

end
end Microstates.GaussianChain
