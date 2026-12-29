import Microstates.SpectralTransfer
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Microstates.RegularizedLog
open Filter Topology Set MeasureTheory Real SpectralTransfer
noncomputable section
variable {J : Type*} {I : J → Type*} [∀ j, Fintype (I j)] {L : Filter J}
    {μ : Measure ℝ} [IsFiniteMeasure μ] {B : ℝ}
    {a : ∀ j, I j → ℝ} {w : J → ℝ}

theorem lower (hm : Moments L w a μ) (hs : ∀ᵐ x ∂μ, x ∈ Ioc 0 B)
    (ha : ∀ᶠ j in L, ∀ i, a j i ∈ Icc 0 B) (hw : ∀ᶠ j in L, 0 ≤ w j)
    (hi : Integrable (fun x => log (max x 0)) μ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ j in L, (∫ x, log (max x 0) ∂μ) - 1 ≤ w j * ∑ i, log (r + a j i) := by
  let f (x : ℝ) := log (r + max x 0)
  have hf : Continuous f := (continuous_const.add (continuous_id.max continuous_const)).log
    (fun x => (add_pos_of_pos_of_nonneg hr (le_max_right x 0)).ne')
  have hs' : ∀ᵐ x ∂μ, x ∈ Icc 0 B := hs.mono fun _ hx => ⟨hx.1.le,hx.2⟩
  have he : Integrable f μ := by
    have h : IntegrableOn f (Icc 0 B) μ := hf.continuousOn.integrableOn_compact isCompact_Icc
    rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hs'] at h
  have hl : (∫ x, log (max x 0) ∂μ) ≤ ∫ x, f x ∂μ := by
    apply integral_mono_ae hi he
    filter_upwards [hs] with x hx
    exact log_le_log (lt_max_of_lt_left hx.1) (le_add_of_nonneg_left hr.le)
  filter_upwards [ha,(hm.test hs' ha hw hf).eventually
    (le_mem_nhds (show (∫ x, log (max x 0) ∂μ) - 1 < ∫ x, f x ∂μ by linarith))] with j hj ht
  simpa only [f,fun i => max_eq_left (hj i).1] using ht

end
end Microstates.RegularizedLog
