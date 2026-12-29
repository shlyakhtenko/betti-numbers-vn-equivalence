import Microstates.StripSemifinite

namespace Microstates.StripDistance
open MeasureTheory CutAction StripRegular StripAlgebra StripProjection
  ContinuousLinearMap
open scoped InnerProductSpace ENNReal symmDiff
noncomputable section
variable {Ω G : Type*} [MeasurableSpace Ω] [Group G] (a : Data G Ω) (b : Exhaustion a)
  {s t : Set Ω}

theorem difference {μ : Measure Ω} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (x : Lp ℂ 2 μ) :
    cut μ hs (cut μ hs x - cut μ ht x) - cut μ ht (cut μ hs x - cut μ ht x) =
      cut μ (hs.symmDiff ht) x := by
  let y := cut μ hs x - cut μ ht x
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (cut μ hs y) (cut μ ht y),apply_ae hs y,apply_ae ht y,
    Lp.coeFn_sub (cut μ hs x) (cut μ ht x),apply_ae hs x,apply_ae ht x,
    apply_ae (hs.symmDiff ht) x] with w hw ha hb hc hd he hf
  change (cut μ hs y - cut μ ht y) w = _
  change y w = _ at hc
  rw [hw,Pi.sub_apply,ha,hb,hf]
  by_cases h : w ∈ s <;> by_cases k : w ∈ t <;>
    simp only [Set.indicator,Set.mem_symmDiff,h,k,hc,Pi.sub_apply,hd,he] <;> simp_all

theorem square (hs : MeasurableSet s) (ht : MeasurableSet t) :
    star (diag a hs - diag a ht)*(diag a hs - diag a ht) = diag a (hs.symmDiff ht) := by
  rw [star_sub,(projection a hs).isSelfAdjoint.star_eq,(projection a ht).isSelfAdjoint.star_eq]
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext k
  simp only [mul_apply,sub_apply,lp.coeFn_sub,Pi.sub_apply,StripRegular.coord]
  exact difference (hs.preimage (a.preserves k).measurable)
    (ht.preimage (a.preserves k).measurable) (x k)

def delta (g : G) := diag a (a.meas 1) - left a g*diag a (a.meas 1)*star (left a g)

theorem displacement (g : G) :
    (StripWeight.trace a b (star (delta a g)*delta a g)).toReal / 2 = 1 - a.q g := by
  rw [delta,subgraph,square,StripSemifinite.diagonal,symmDiff_comm]
  exact a.displacement g

theorem finite (g : G) :
    StripWeight.trace a b (star (delta a g)*delta a g) ≠ ⊤ := by
  rw [delta,subgraph,square,StripSemifinite.diagonal]
  have h := a.finite 1
  have k := a.finite g⁻¹
  finiteness

end
end Microstates.StripDistance
