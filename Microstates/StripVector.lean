import Microstates.StripProjection

namespace Microstates.StripVector
open MeasureTheory StripProjection
open scoped InnerProductSpace
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {s t : Set Ω}
local notation "H" => Lp ℂ 2 μ

def vec (hs : MeasurableSet s) (fs : μ s ≠ ⊤) : H := indicatorConstLp 2 hs fs (1 : ℂ)

theorem eval (hs : MeasurableSet s) (fs : μ s ≠ ⊤) :
    ⇑(vec hs fs) =ᵐ[μ] s.indicator (fun _ => (1:ℂ)) := indicatorConstLp_coeFn

theorem pair (hs : MeasurableSet s) (ht : MeasurableSet t) (fs : μ s ≠ ⊤) (ft : μ t ≠ ⊤) :
    ⟪vec hs fs,vec ht ft⟫_ℂ = (μ.real (s ∩ t) : ℂ) :=
  L2.inner_indicatorConstLp_one_indicatorConstLp_one hs ht fs ft

theorem project (hs : MeasurableSet s) (ht : MeasurableSet t) (ft : μ t ≠ ⊤) :
    cut μ hs (vec ht ft) = vec (hs.inter ht)
      (ne_top_of_le_ne_top ft (measure_mono Set.inter_subset_right)) := by
  apply Lp.ext
  filter_upwards [apply_ae hs (vec ht ft),eval ht ft,eval (hs.inter ht)
    (ne_top_of_le_ne_top ft (measure_mono Set.inter_subset_right))] with a ha hb hc
  rw [ha,hc]
  by_cases h : a ∈ s <;> by_cases k : a ∈ t <;> simp [Set.indicator,h,k,hb]

theorem nested (hs : MeasurableSet s) (ht : MeasurableSet t) (fs : μ s ≠ ⊤) (ft : μ t ≠ ⊤)
    (h : s ⊆ t) : cut μ hs (vec ht ft) = vec hs fs := by
  rw [project]
  congr 1
  exact Set.inter_eq_self_of_subset_left h

theorem pair_cut (hs : MeasurableSet s) (ht : MeasurableSet t) (fs : μ s ≠ ⊤) :
    ⟪vec hs fs,cut μ ht (vec hs fs)⟫_ℂ = (μ.real (t ∩ s) : ℂ) := by
  rw [project,pair,Set.inter_eq_self_of_subset_right Set.inter_subset_right]

end
end Microstates.StripVector
