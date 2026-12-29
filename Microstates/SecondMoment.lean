import Microstates.HighProbability
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

namespace Microstates.SecondMoment
open MeasureTheory Filter Topology HighProbability
open scoped ComplexConjugate
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℂ}

theorem centered (hf : Integrable f μ) (hg : Integrable (fun ω => f ω * conj (f ω)) μ)
    (z : ℂ) :
    Integrable (fun ω => ‖f ω - z‖ ^ 2) μ ∧
    (∫ ω, ‖f ω - z‖ ^ 2 ∂μ) =
      ((∫ ω, f ω * conj (f ω) ∂μ) - (∫ ω, f ω ∂μ) * conj z -
      z * conj (∫ ω, f ω ∂μ) + z * conj z).re := by
  have he : (fun ω => ‖f ω - z‖ ^ 2) =
      fun ω => (f ω * conj (f ω) - f ω * conj z - z * conj (f ω) + z * conj z).re := by
    funext ω
    rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
      Complex.normSq_eq_conj_mul_self, map_sub]
    congr 1
    ring
  rw [he]
  have hc : Integrable (fun ω => conj (f ω)) μ :=
    hf.mono (Complex.continuous_conj.comp_aestronglyMeasurable hf.1)
      (Eventually.of_forall fun ω => by simp)
  have h₁ : Integrable (fun ω => f ω * conj (f ω) - f ω * conj z) μ := hg.sub (hf.mul_const (conj z))
  have h₂ : Integrable (fun ω => f ω * conj (f ω) - f ω * conj z - z * conj (f ω)) μ := h₁.sub (hc.const_mul z)
  have h₃ := h₂.add (integrable_const (μ := μ) (z * conj z))
  refine ⟨h₃.re,?_⟩
  refine (integral_re h₃).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add h₂ (integrable_const (z * conj z)),integral_sub h₁ (hc.const_mul z),
    integral_sub hg (hf.mul_const _), integral_mul_const,integral_const_mul,integral_conj]
  simp

theorem probability {W : ℕ → Type*} [∀ k, MeasurableSpace (W k)] {ν : ∀ k, Measure (W k)}
    [∀ k, IsProbabilityMeasure (ν k)] {X : ∀ k, W k → ℂ} {z : ℂ}
    (hf : ∀ k, Integrable (X k) (ν k))
    (hg : ∀ k, Integrable (fun ω => X k ω * conj (X k ω)) (ν k))
    (hm : Tendsto (fun k => ∫ ω, X k ω ∂ν k) atTop (𝓝 z))
    (hs : Tendsto (fun k => ∫ ω, X k ω * conj (X k ω) ∂ν k) atTop (𝓝 (z * conj z)))
    {δ : ℝ} (hd : 0 < δ) : holds ν (fun k ω => ‖X k ω - z‖ < δ) := by
  have hc := (Complex.continuous_re.tendsto _).comp (((hs.sub (hm.mul_const (conj z))).sub
    ((hm.star).const_mul z)).add_const (z * conj z))
  have ht : Tendsto (fun k => ∫ ω, ‖X k ω - z‖ ^ 2 ∂ν k) atTop (𝓝 0) := by
    simp_rw [fun k => (centered (hf k) (hg k) z).2]
    simpa [Function.comp_def,Complex.star_def] using hc
  have hu := ht.div_const (δ^2)
  rw [zero_div] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => measureReal_nonneg) fun k => ?_
  rw [le_div_iff₀ (sq_pos_of_pos hd),mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg _))
    (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      (centered (hf k) (hg k) z).1 (δ^2))
  intro ω hω
  exact pow_le_pow_left₀ hd.le (le_of_not_gt hω) 2

end Microstates.SecondMoment
