import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! The change of scales after (4.1). The packing profile can oscillate.
We only use a limsup along positive radii. -/
namespace Microstates.Packing
open Filter Topology Real

noncomputable def slope (P : ℝ → ℝ) (x : ℝ) := P x / |log x|

/-- A gain of d log(c/ε) from b ε to ε² forces lower bound d on the upper slope. -/
theorem slope_lower_bound {P : ℝ → ℝ} {b c d : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hbounded : IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) (slope P))
    (hlower : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 ≤ P x)
    (hstep : ∀ᶠ ε in 𝓝[>] (0 : ℝ), P (b * ε) + d * log (c / ε) ≤ P (ε ^ 2)) :
    d ≤ limsup (slope P) (𝓝[>] (0 : ℝ)) := by
  let D := limsup (slope P) (𝓝[>] (0 : ℝ))
  by_contra! h
  change D < d at h
  let a := (d - D) / 4
  have ha : 0 < a := by unfold a; linarith
  have hgap : 0 < d - D - 3 * a := by unfold a; linarith
  have hfreq : ∃ᶠ x in 𝓝[>] (0 : ℝ), D - a < slope P x :=
    frequently_lt_of_lt_limsup (isCoboundedUnder_le_of_eventually_le _
      (hlower.mono fun _ hx => div_nonneg hx (abs_nonneg _))) (sub_lt_self D ha)
  have hu : ∀ᶠ x in 𝓝[>] (0 : ℝ), slope P x < D + a :=
    eventually_lt_of_limsup_lt (lt_add_of_pos_right D ha) hbounded
  have hd : Tendsto (fun x : ℝ => x / b) (𝓝[>] 0) (𝓝[>] 0) := by
    have h0 : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using h0.div_const b, ?_⟩
    filter_upwards [eventually_mem_nhdsWithin] with x hx
    exact div_pos hx hb
  have hs : Tendsto (fun x : ℝ => x ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    have h0 : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using h0.pow 2, ?_⟩
    filter_upwards [eventually_mem_nhdsWithin] with x hx
    exact pow_pos (show (0 : ℝ) < x from hx) 2
  have hlog := tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot 0)
  have hlarge := (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero).eventually
    (eventually_gt_atTop (((D - a) * log b - d * log c) / (d - D - 3 * a)))
  obtain ⟨x, hlo, hx, hxl, he, hbig, hpack, hup⟩ :=
    (hfreq.and_eventually (eventually_mem_nhdsWithin.and (hlog.and
      (hd.eventually (hlog.and (hlarge.and (hstep.and (hs.eventually hu)))))))).exists
  have hε : 0 < x / b := div_pos hx hb
  have hid : b * (x / b) = x := mul_div_cancel₀ x hb.ne'
  have hlogx : log x = log b + log (x / b) := by rw [← log_mul hb.ne' hε.ne', hid]
  have hg := (div_lt_iff₀ hgap).mp hbig
  rw [hid, log_div hc.ne' hε.ne'] at hpack
  rw [slope, abs_of_neg hxl, lt_div_iff₀ (neg_pos.mpr hxl), hlogx] at hlo
  have hsq : log ((x / b) ^ 2) < 0 := by rw [log_pow]; norm_num; linarith
  rw [slope, abs_of_neg hsq, div_lt_iff₀ (neg_pos.mpr hsq), log_pow] at hup
  norm_num at hup
  simp only [Function.comp_apply] at hg
  linarith only [hup, hpack, hg, hlo]

end Microstates.Packing
