import Microstates.SemicirclePhase
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

namespace Microstates.CircleApprox
open MeasureTheory Filter
open scoped Topology
noncomputable section

theorem continuousApprox (f : UnitAddCircle → ℝ) (hf : MemLp f 2 volume) :
    ∃ g : ℕ → C(UnitAddCircle, ℝ), ∀ᵐ z ∂volume,
      Tendsto (fun n => g n z) atTop (𝓝 (f z)) := by
  have hd : DenseRange (ContinuousMap.toLp 2 (volume : Measure UnitAddCircle) ℝ :
      C(UnitAddCircle, ℝ) →L[ℝ] Lp ℝ 2 volume) :=
    ContinuousMap.toLp_denseRange ℝ volume ℝ (by norm_num)
  obtain ⟨v,hv,lim⟩ := mem_closure_iff_seq_limit.mp (hd (hf.toLp f))
  choose u eu using hv
  have hu : Tendsto (fun n => ContinuousMap.toLp 2 volume ℝ (u n)) atTop (𝓝 (hf.toLp f)) := by
    simp_rw [eu]
    exact lim
  obtain ⟨r,_,hr⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  refine ⟨fun n => u (r n), ?_⟩
  have each (n : ℕ) : ContinuousMap.toLp 2 volume ℝ (u (r n)) =ᵐ[volume] u (r n) :=
    ContinuousMap.coeFn_toLp _ _
  filter_upwards [hr, hf.coeFn_toLp, ae_all_iff.mpr each] with z hz ez eq
  rw [← ez]
  exact hz.congr eq

theorem bounded (f : UnitAddCircle → ℝ) (hf : Measurable f) (M : ℝ) (hM : 0 ≤ M)
    (h : ∀ᵐ z ∂volume, ‖f z‖ ≤ M) :
    ∃ g : ℕ → C(UnitAddCircle, ℂ), (∀ n, ‖g n‖ ≤ M) ∧
      ∀ᵐ z ∂volume, Tendsto (fun n => g n z) atTop (𝓝 (f z : ℂ)) := by
  obtain ⟨u,hu⟩ := continuousApprox f (MemLp.of_bound hf.aestronglyMeasurable M h)
  let b : C(ℝ, ℂ) := ⟨fun x => ((max (-M) (min M x) : ℝ) : ℂ), by fun_prop⟩
  refine ⟨fun n => b.comp (u n), fun n => (ContinuousMap.norm_le _ hM).mpr ?_, ?_⟩
  · intro z
    change ‖((max (-M) (min M (u n z)) : ℝ) : ℂ)‖ ≤ M
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  · filter_upwards [hu,h] with z hz hb
    rw [Real.norm_eq_abs, abs_le] at hb
    have e : b (f z) = (f z : ℂ) := by simp [b, min_eq_right hb.2, max_eq_right hb.1]
    rw [← e]
    exact (b.continuous.tendsto _).comp hz

end
end Microstates.CircleApprox
