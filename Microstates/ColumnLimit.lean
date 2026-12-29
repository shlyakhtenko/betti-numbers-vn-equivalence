import Microstates.CutLoss

namespace Microstates.ColumnLimit
open Complementation ContinuousLinearMap PartialPolar RangeTrace Rectangular MatrixTrace
  MeasureTheory FieldLimit PolarCovariance
open scoped ENNReal
noncomputable section

variable {G I F Ω : Type*} [Group G] [Fintype I] [Fintype F] [MeasurableSpace Ω]
local notation "HI" => PiLp 2 (fun _ : I => GroupHilbert G)
local notation "HF" => PiLp 2 (fun _ : F => GroupHilbert G)

open Filter Topology Blocks
variable {ι : Type*} [Countable ι]

omit [Countable ι] in
theorem converge (U : Finset ι → Submodule ℂ HF) [∀ s, (U s).HasOrthogonalProjection]
    (hu : Monotone U) :
    Tendsto (fun s => ENNReal.ofReal (tr (U s).starProjection)) atTop
      (𝓝 (ENNReal.ofReal (tr (⨆ s, U s).topologicalClosure.starProjection))) := by
  classical
  apply ENNReal.tendsto_ofReal
  simp only [tr, groupVectorFunctional, block_apply]
  refine tendsto_finsetSum _ fun i _ => ?_
  have h := Submodule.starProjection_tendsto_closure_iSup U hu
    (PiLp.single 2 i (groupDelta (1 : G)))
  exact Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_const_nhds.inner ((PiLp.continuous_apply 2 (fun _ : F => GroupHilbert G) i).continuousAt.tendsto.comp h))

theorem budget (μ : Measure Ω) (U : Ω → Finset ι → Submodule ℂ HF)
    [∀ ω s, (U ω s).HasOrthogonalProjection] (hu : ∀ ω, Monotone (U ω))
    (hm : ∀ s, Measurable (fun ω => tr (U ω s).starProjection))
    (p : ι → ℝ≥0∞)
    (hb : ∀ s, (∫⁻ ω, ENNReal.ofReal (tr (U ω s).starProjection) ∂μ) ≤ ∑ i ∈ s, p i) :
    (∫⁻ ω, ENNReal.ofReal (tr (⨆ s, U ω s).topologicalClosure.starProjection) ∂μ)
      ≤ ∑' i, p i := by
  let f := fun s ω => ENNReal.ofReal (tr (U ω s).starProjection)
  have he (ω) := (converge (U ω) (hu ω)).liminf_eq
  simp_rw [← he]
  refine (lintegral_liminf_le (μ := μ) (f := f) (u := atTop)
    (fun s => (hm s).ennreal_ofReal)).trans ?_
  refine liminf_le_of_le (h := ?_)
  intro b h
  obtain ⟨s,hs⟩ := h.exists
  exact hs.trans ((hb s).trans (ENNReal.sum_le_tsum s))

end
end Microstates.ColumnLimit
