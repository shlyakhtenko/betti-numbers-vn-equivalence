import Microstates.Jung

namespace Microstates.OneBounded
open Filter Topology MicrostateProfile Real
noncomputable section
variable {A : Type*} [NormedRing A] [Algebra ℂ A] {n : ℕ} (τ : A →ₗ[ℂ] ℂ) (X : Fin n → A)

/-- Jung's packing bound on a tuple at the fixed cutoff. -/
def Tuple : Prop :=
  ∃ B : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), Jung.packing τ X a ≤ |log a| + B

theorem dimension_le (h : Tuple τ X) (hne : Approximable τ X (Jung.cutoff X)) :
    Jung.deltaZero τ X hne ≤ 1 := by
  obtain ⟨B,hB⟩ := h
  rw [Jung.deltaZero_eq]
  have hR : 0 ≤ Jung.cutoff X := le_trans (by norm_num) (Jung.cutoff_ge X)
  by_contra! h
  obtain ⟨b,hb,hb'⟩ := exists_between h
  have hf := frequently_lt_of_lt_limsup
    (isCoboundedUnder_le_of_eventually_le _ (slope_nonneg τ X hR)) hb'
  have ht : Tendsto (fun a => |log a|) (𝓝[>] (0 : ℝ)) atTop :=
    (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero).congr' (by
      filter_upwards [tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot 0)] with a ha
      exact (abs_of_neg ha).symm)
  obtain ⟨a,ha,hp,hl,hs,hu⟩ := (hf.and_eventually
    (eventually_mem_nhdsWithin.and ((ht.eventually (eventually_gt_atTop 0)).and
      ((ht.eventually (eventually_gt_atTop (B/(b-1)))).and hB)))).exists
  rw [Jung.packing_eq τ X hne hp] at hu
  rw [Packing.slope,lt_div_iff₀ hl] at ha
  have hn := (div_lt_iff₀ (sub_pos.mpr hb)).mp hs
  linarith only [hn,hu,ha]

end
end Microstates.OneBounded
