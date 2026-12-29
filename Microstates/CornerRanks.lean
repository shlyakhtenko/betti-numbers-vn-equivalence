import Microstates.MatrixCut
import Microstates.CutRank

namespace Microstates.CornerRanks
open MatrixTuple MatrixCut Filter Topology
noncomputable section
variable {n r K : ℕ} {M L : ℕ → ℕ} {b : ℂ}

theorem bounds [NeZero n] [∀ k, NeZero (M k)] (c : ∀ k, Cut (n*M k) (L k))
    (h : Tendsto (fun k => tr (proj (c k))) atTop (𝓝 (b/n)))
    (hm : Tendsto M atTop atTop) (hb : 0 < ‖b‖)
    (hr : 2 ≤ (r:ℝ)*‖b‖) (hk : ‖b‖ < K) :
    Tendsto L atTop atTop ∧ ∀ᶠ k in atTop, L k ≤ K*M k ∧ M k ≤ r*L k := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hh : Tendsto (fun k => (L k:ℝ) / M k) atTop (𝓝 ‖b‖) := by
    have he (k) : ‖tr (proj (c k))‖ * n = (L k:ℝ) / M k := by
      rw [weight,norm_div,Complex.norm_natCast,Complex.norm_natCast,Nat.cast_mul]
      field_simp
    simpa only [he,norm_div,Complex.norm_natCast,div_mul_cancel₀ _ hn] using h.norm.mul_const (n:ℝ)
  have hu : ∀ᶠ k in atTop, L k ≤ K*M k ∧ M k ≤ r*L k := by
    filter_upwards [hh.eventually (Ioi_mem_nhds (half_lt_self hb)),
      hh.eventually (gt_mem_nhds hk)] with k h₁ h₂
    have hp : 0 < (M k:ℝ) := by exact_mod_cast NeZero.pos (M k)
    have hl := (lt_div_iff₀ hp).mp h₁
    have ha := (div_lt_iff₀ hp).mp h₂
    have he : (M k:ℝ) ≤ r*L k := by
      linarith [mul_le_mul_of_nonneg_left hl.le (Nat.cast_nonneg r : (0:ℝ) ≤ r),
        mul_le_mul_of_nonneg_right hr hp.le]
    exact ⟨by exact_mod_cast ha.le,by exact_mod_cast he⟩
  refine ⟨tendsto_atTop.2 fun i => ?_,hu⟩
  filter_upwards [hu,hm.eventually (eventually_gt_atTop (r*i))] with k hk' he
  exact le_of_not_gt fun hlt => he.not_ge (hk'.2.trans (Nat.mul_le_mul_left _ hlt.le))

end
end Microstates.CornerRanks
