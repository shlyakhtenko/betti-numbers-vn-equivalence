import Microstates.ChannelRisk

namespace Microstates.ChannelClip
open MeasureTheory Real ChannelRisk
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p K r : ℝ} {P : E → E}

def clip (p K : ℝ) (P : E → E) (y : E) :=
  if ‖√p • y - P y‖ ≤ K then P y else √p • y

theorem measurable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (hP : Measurable P) (p K : ℝ) : Measurable (clip p K P) := by
  unfold clip
  apply Measurable.ite (measurableSet_le (by fun_prop) measurable_const) hP
  fun_prop

theorem error (hp : 0 < p) (K : ℝ) (P : E → E) (x z : E) :
    loss p (clip p K P) x z =
      if ‖√p • x - (P (x + (√p)⁻¹ • z) - z)‖ ≤ K then loss p P x z else ‖√p • x‖^2 := by
  have he : √p • (x + (√p)⁻¹ • z) - P (x + (√p)⁻¹ • z) =
      √p • x - (P (x + (√p)⁻¹ • z) - z) := by
    rw [smul_add,smul_inv_smul₀ (sqrt_pos.mpr hp).ne']
    abel
  rw [loss,clip,he]
  split
  · rfl
  · rw [smul_add,smul_inv_smul₀ (sqrt_pos.mpr hp).ne',add_sub_cancel_right]

theorem bounded (hp : 0 < p) (hk : 0 ≤ K) (P : E → E) {x : E} (hx : ‖√p • x‖ ≤ K) (z : E) :
    loss p (clip p K P) x z ≤ (2*K)^2 := by
  rw [error hp]
  split
  next h =>
    apply pow_le_pow_left₀ (norm_nonneg _)
    have he := norm_sub_le (√p • x) (√p • x - (P (x + (√p)⁻¹ • z) - z))
    rw [sub_sub_cancel] at he
    linarith
  next => exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) _

theorem good (hp : 0 < p) {x z : E} (hx : ‖√p • x‖ + √r ≤ K)
    (h : loss p P x z ≤ r) : loss p (clip p K P) x z ≤ r := by
  rw [error hp,if_pos]
  · exact h
  apply (norm_sub_le _ _).trans
  exact (add_le_add_right (le_sqrt_of_sq_le h) _).trans hx

end
end Microstates.ChannelClip
