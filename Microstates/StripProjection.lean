import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace Microstates.StripProjection
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {s t : Set Ω}
local notation "H" => Lp ℂ 2 μ

set_option maxHeartbeats 400000

theorem exists_cut (hs : MeasurableSet s) : ∃ T : H →L[ℂ] H, ∀ x, ⇑(T x) =ᵐ[μ] s.indicator x := by
  let f := fun x : Lp ℂ 2 μ => ((Lp.memLp x).indicator hs).toLp _
  have e (x) : ⇑(f x) =ᵐ[μ] s.indicator x := MemLp.coeFn_toLp _
  let L : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ := {
    toFun := f
    map_add' := by
      intro x y
      apply Lp.ext
      filter_upwards [e (x+y),Lp.coeFn_add x y,Lp.coeFn_add (f x) (f y),e x,e y]
        with a ha hb hc hd he
      change f (x+y) a = _
      rw [ha,hc,Pi.add_apply,hd,he]
      by_cases h : a ∈ s
      · simp only [Set.indicator_of_mem h,hb,Pi.add_apply]
      · simp [h]
    map_smul' := by
      intro c x
      apply Lp.ext
      filter_upwards [e (c • x),Lp.coeFn_smul c x,Lp.coeFn_smul c (f x),e x]
        with a ha hb hc hd
      change f (c • x) a = (c • f x) a
      rw [ha,hc,Pi.smul_apply,hd]
      by_cases h : a ∈ s <;> simp [h,hb] }
  refine ⟨L.mkContinuous 1 (fun x => ?_),e⟩
  rw [one_mul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [e x] with a ha
  change ‖f x a‖ ≤ _
  rw [ha]
  exact norm_indicator_le_norm_self _ _

def cut (μ : Measure Ω) (hs : MeasurableSet s) := (exists_cut (μ := μ) hs).choose

theorem apply_ae (hs : MeasurableSet s) (x : H) :
    ⇑(cut μ hs x) =ᵐ[μ] s.indicator x := (exists_cut hs).choose_spec x

theorem product (hs : MeasurableSet s) (ht : MeasurableSet t) :
    cut μ hs * cut μ ht = cut μ (hs.inter ht) := by
  apply ContinuousLinearMap.ext
  intro x
  rw [mul_apply]
  apply Lp.ext
  filter_upwards [apply_ae hs (cut μ ht x),apply_ae ht x,apply_ae (hs.inter ht) x]
    with a ha hb hc
  rw [ha,hc]
  by_cases h : a ∈ s <;> by_cases k : a ∈ t <;> simp [Set.indicator,h,k,hb]

theorem adj (hs : MeasurableSet s) : star (cut μ hs) = cut μ hs := by
  rw [star_eq_adjoint]
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [adjoint_inner_left,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [apply_ae hs x,apply_ae hs y] with a ha hb
  rw [ha,hb]
  by_cases h : a ∈ s <;> simp [h]

theorem proj (hs : MeasurableSet s) : IsStarProjection (cut μ hs) := by
  refine ⟨?_,adj hs⟩
  change cut μ hs * cut μ hs = _
  rw [product]
  simp

end
end Microstates.StripProjection
