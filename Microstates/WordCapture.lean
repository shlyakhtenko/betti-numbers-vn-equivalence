import Microstates.RealCocycle

namespace Microstates.WordCapture
open Complementation LocalWords LocalGram RealCocycle StageModel SemidirectProduct
  FreeComplements Filter
open scoped Topology
noncomputable section
local notation "W" => GroupHilbert G

structure Good (c : G → W) : Prop where
  cocycle : IsRegularCocycle c
  base : ∀ k : K, c (inr k) = 0
  supported : ∀ g, finite (c g)
  real : ∀ g h, (c g h).im = 0

theorem finite_input (T : W →L[ℂ] W) {v : W} {ε : ℝ}
    (hv : ‖v‖ < ε) (ht : ‖T (B v) - groupDelta 1‖ < ε) :
    ∃ w : W, finite w ∧ ‖w‖ < ε ∧ ‖T (B w) - groupDelta 1‖ < ε := by
  let S := {w : W | ‖w‖ < ε} ∩ {w : W | ‖T (B w) - groupDelta 1‖ < ε}
  have hs : IsOpen S := (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt (((T.continuous.comp B.continuous).sub continuous_const).norm) continuous_const)
  obtain ⟨w,hw,hf⟩ := RealCocycle.truncate v S hs ⟨hv,ht⟩
  exact ⟨w,hf,hw⟩

theorem capture (T : W →L[ℂ] W) (w : G)
    (formula : ∀ c : G → W, IsRegularCocycle c → c b = 0 → c w = T (c a))
    {ε : ℝ} (he : 0 < ε) {v : W} (hv : ‖v‖ < ε) (ht : ‖T (B v) - groupDelta 1‖ < ε) :
    ∃ c : G → W, Good c ∧ (∀ i, ‖c (letter family i)‖ < ε) ∧ ‖c w - groupDelta 1‖ < ε := by
  obtain ⟨z,hf,hz,hT⟩ := finite_input T hv ht
  obtain ⟨c,hc,hk,hx,hy,h0,hb,ha⟩ := prescribed z (leftRegular (x*b)⁻¹ z)
  have hs := all_finite hc hk (hx.symm ▸ average_finite hf)
    (hy.symm ▸ average_finite (shift _ hf)) h0
  have small (i : Fin 3) : ‖c (letter family i)‖ < ε := by
    fin_cases i
    · change ‖c x‖ < ε
      rw [hx]
      exact (average_bound _).trans_lt hz
    · change ‖c y‖ < ε
      rw [hy]
      exact (average_bound _).trans_lt (by rw [LinearIsometryEquiv.norm_map]; exact hz)
    · change ‖c (letter family 2)‖ < ε
      rwa [h0,norm_zero]
  have hw : c w = T (B z) := (formula c hc hb).trans (congrArg T ha)
  refine ⟨fun g => part (c g),⟨cocycle hc,?_,fun g => part_finite (hs g),fun _ _ => rfl⟩,
    fun i => (contract _).trans_lt (small i),(error _).trans_lt ?_⟩
  · intro k
    simp only [hk]
    exact lp.ext (funext fun _ => Complex.ofReal_zero)
  · rwa [hw]

end
end Microstates.WordCapture
