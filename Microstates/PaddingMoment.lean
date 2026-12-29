import Mathlib.Data.Set.Finite.List
import Microstates.PaddingRatio
import Microstates.MicrostateProfile

namespace Microstates.PaddingMoment
open PaddingRatio MicrostateProfile Filter Topology

theorem error {a d : ℝ} {x y u v z : ℂ} (ha : 0 ≤ a) (hb : a ≤ 1)
    (hx : ‖x-u‖ < d/2) (hy : ‖y-v‖ < d/2) (hz : ‖a • u + (1-a) • v - z‖ < d/2) :
    ‖a • x + (1-a) • y - z‖ < d := by
  rw [show a • x + (1-a) • y - z =
      (a • (x-u) + (1-a) • (y-v)) + (a • u + (1-a) • v - z) by
        rw [smul_sub,smul_sub]; abel]
  have h := (norm_add_le (a • (x-u)) ((1-a) • (y-v))).trans
    (by rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,
      abs_of_nonneg (sub_nonneg.mpr hb)]
        exact add_le_add (mul_le_mul_of_nonneg_left hx.le ha)
          (mul_le_mul_of_nonneg_left hy.le (sub_nonneg.mpr hb)) :
      _ ≤ a*(d/2)+(1-a)*(d/2))
  exact (norm_add_le _ _).trans_lt (by linarith)

theorem tests {a : ℝ} (ha : 0 < a) (hb : a ≤ 1) {K : ℕ} (hk : 0 < K)
    {n : ℕ} (t : Tolerance) (u v : List (Fin n) → ℂ) :
    ∀ᶠ N : ℕ in atTop, ∀ w ∈ {w : List (Fin n) | w.length ≤ t.m},
      ‖ratio a K N • u w + (1-ratio a K N) • v w -
        (a • u w + (1-a) • v w)‖ < t.γ/2 := by
  refine (eventually_all_finite (List.finite_length_le (Fin n) t.m)).mpr fun w _ => ?_
  have hl := limit ha hb hk
  have h := (hl.smul_const (u w)).add (((tendsto_const_nhds (x := (1:ℝ))).sub hl).smul_const (v w))
  simpa only [Metric.mem_ball,dist_eq_norm] using
    h.eventually (Metric.ball_mem_nhds _ (half_pos t.pos))

end Microstates.PaddingMoment
