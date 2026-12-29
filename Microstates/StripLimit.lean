import Microstates.StripCrossed

namespace Microstates.StripLimit
open MeasureTheory CutAction StripRegular StripMirror StripAlgebra StripCrossed StripVector
  Filter
open scoped InnerProductSpace Classical symmDiff Topology
noncomputable section
variable {Ω G : Type*} [MeasurableSpace Ω] [Group G] (a : Data G Ω) (b : Exhaustion a)
  {s : Set Ω}
local notation "Op" => (Hilb a →L[ℂ] Hilb a)
include b

theorem tail (hs : MeasurableSet s) (fs : a.μ s ≠ ⊤) :
    Tendsto (fun n => a.μ ((s ∩ b.S n) ∆ s)) atTop (𝓝 0) := by
  let D := fun n => s \ (s ∩ b.S n)
  have hm : Antitone D := fun _ _ h => Set.diff_subset_diff_right
    (Set.inter_subset_inter_right _ (b.mono h))
  have he : (⋂ n, D n) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro w hw
    obtain ⟨n,hn⟩ := b.cover w
    obtain ⟨h,k⟩ := Set.mem_iInter.mp hw n
    exact k ⟨h,hn⟩
  have ht := tendsto_measure_iInter_atTop (μ := a.μ)
    (fun n => (hs.diff (hs.inter (b.meas n))).nullMeasurableSet)
    hm ⟨0,ne_top_of_le_ne_top fs (measure_mono Set.diff_subset)⟩
  rw [he,measure_empty] at ht
  refine ht.congr (fun n => ?_)
  simp only [Function.comp_apply,symmDiff_of_le (show s ∩ b.S n ≤ s from Set.inter_subset_left)]

theorem converge (hs : MeasurableSet s) (fs : a.μ s ≠ ⊤) :
    Tendsto (fun n => diag a hs (vector a b n)) atTop (𝓝 (vac a (vec hs fs))) := by
  let B := lp.singleContinuousLinearMap ℂ (fun _ : G => Lp ℂ 2 a.μ) 2 1
  have h : Tendsto (fun n => StripProjection.cut a.μ hs (vec (b.meas n) (b.finite n)))
      atTop (𝓝 (vec hs fs)) := by
    simp only [StripVector.project]
    exact tendsto_indicatorConstLp_set (p := 2) (c := (1:ℂ)) (hs := hs) (hμs := fs)
      (ht := fun n => hs.inter (b.meas n))
      (hμt := fun n => ne_top_of_le_ne_top (b.finite n) (measure_mono Set.inter_subset_right))
      (by norm_num) (tail a b hs fs)
  simp only [vector,diag_vac]
  exact (B.continuous.tendsto _).comp h

end
end Microstates.StripLimit
