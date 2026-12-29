import Microstates.FisherBound
import Microstates.Jung

namespace Microstates.EntropyFromFisher
open Filter Topology Real MeasureTheory Set LogTail FisherCut MicrostateProfile
noncomputable section
variable {μ : Measure ℝ} [IsFiniteMeasure μ] {K r C : ℝ} {J : ℝ → ℝ}
    {A : Type*} [NormedRing A] [Algebra ℂ A] {n : ℕ} (τ : A →ₗ[ℂ] ℂ) (X : Fin n → A)

def Comparison (J : ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ᶠ a in 𝓝[>] (0 : ℝ), Jung.packing τ X a +
    (∫ u in Ioc 0 (2 * |log a|), J u) / 2 ≤ n * |log a| + C

variable (hk : 0 ≤ K) (hi : ∀ T, IntegrableOn J (Ioc 0 T))
    (hj : ∀ u > 0, r ≤ J u + mass μ u + K * level u)
    (hc : Comparison τ X J C)
include hk hi hj hc

theorem bounded (hlog : Integrable (fun t : ℝ => log (max t 0)) μ) :
    ∃ B : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ),
      Jung.packing τ X a ≤ (n - r) * |log a| + B := by
  refine ⟨C + 2 * (∫ t : ℝ, |log (max t 0)| ∂μ) + 2*K,?_⟩
  filter_upwards [hc] with a ha
  have h := FisherBound.uniform hk hi hj hlog (T := 2 * |log a|) (by positivity)
  linarith only [h,ha]

theorem dimension (hne : Approximable τ X (Jung.cutoff X)) :
    Jung.deltaZero τ X hne ≤ n - r := by
  rw [Jung.deltaZero_eq]
  have hR : 0 ≤ Jung.cutoff X := le_trans (by norm_num) (Jung.cutoff_ge X)
  by_contra! h
  obtain ⟨b,hb,hb'⟩ := exists_between h
  obtain ⟨d,hd,hd'⟩ := exists_between (show (n : ℝ) - b < r by linarith)
  have hf := frequently_lt_of_lt_limsup
    (isCoboundedUnder_le_of_eventually_le _ (slope_nonneg τ X hR)) hb'
  have ht : Tendsto (fun a => |log a|) (𝓝[>] (0 : ℝ)) atTop :=
    (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero).congr' (by
      filter_upwards [tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot 0)] with a ha
      exact (abs_of_neg ha).symm)
  have hg : 0 < b + d - n := by linarith
  have he := (ht.const_mul_atTop (by norm_num : (0:ℝ) < 2)).eventually
    (FisherBound.leading hk hi hj hd')
  obtain ⟨a,ha,hp,hl,hs,hm,hu⟩ := (hf.and_eventually
    (eventually_mem_nhdsWithin.and ((ht.eventually (eventually_gt_atTop 0)).and
      ((ht.eventually (eventually_gt_atTop ((C+2*K)/(b+d-n)))).and
      (he.and hc))))).exists
  rw [Jung.packing_eq τ X hne hp] at hu
  rw [Packing.slope,lt_div_iff₀ hl] at ha
  have hn := (div_lt_iff₀ hg).mp hs
  linarith only [hn,hm,hu,ha]

end
end Microstates.EntropyFromFisher
