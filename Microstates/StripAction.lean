import Microstates.CutAction
import Microstates.StripVector

namespace Microstates.StripAction
open MeasureTheory CutAction StripVector StripProjection
open scoped InnerProductSpace
noncomputable section
variable {Ω G : Type*} [MeasurableSpace Ω] [Group G] (a : Data G Ω)
local notation "H" => Lp ℂ 2 a.μ

def pull (g : G) : H →ₗᵢ[ℂ] H :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (a.preserves g)

theorem compose (g h : G) (x : H) :
    pull a h (pull a g x) = pull a (g*h) x := by
  have e : a.act (g*h) = a.act g ∘ a.act h := funext (a.act_mul g h)
  change Lp.compMeasurePreserving _ (a.preserves h)
    (Lp.compMeasurePreserving _ (a.preserves g) x) =
      Lp.compMeasurePreserving _ (a.preserves (g*h)) x
  rw [← Lp.compMeasurePreserving_comp_apply]
  congr 2
  exact e.symm

theorem identity (x : H) : pull a 1 x = x := by
  have e : a.act 1 = id := funext a.act_one
  change Lp.compMeasurePreserving _ (a.preserves 1) x = _
  conv_rhs => rw [← Lp.compMeasurePreserving_id_apply x]
  congr 2

theorem move (g : G) {s : Set Ω} (hs : MeasurableSet s) (fs : a.μ s ≠ ⊤) :
    pull a g (vec hs fs) = vec (hs.preimage (a.preserves g).measurable)
      (by rwa [(a.preserves g).measure_preimage hs.nullMeasurableSet]) := rfl

theorem fixed (b : Exhaustion a) (n : ℕ) (g : G) :
    pull a g (vec (b.meas n) (b.finite n)) = vec (b.meas n) (b.finite n) := by
  rw [move]
  congr 1
  exact b.inv g n

theorem shift (g k : G) :
    pull a g (vec (a.meas k) (a.finite k)) = vec (a.meas (k*g)) (a.finite (k*g)) := by
  rw [move]
  congr 1
  exact a.cov k g

theorem intertwine (g : G) {s : Set Ω} (hs : MeasurableSet s) (x : H) :
    pull a g (cut a.μ hs x) =
      cut a.μ (hs.preimage (a.preserves g).measurable) (pull a g x) := by
  have e (z : H) : ⇑(pull a g z) =ᵐ[a.μ] z ∘ a.act g :=
    Lp.coeFn_compMeasurePreserving z (a.preserves g)
  apply Lp.ext
  filter_upwards [e (cut a.μ hs x),e x,
    (a.preserves g).quasiMeasurePreserving.ae (apply_ae hs x),
    apply_ae (hs.preimage (a.preserves g).measurable) (pull a g x)] with w hw hx hu hv
  rw [hw,hv,Function.comp_apply,hu]
  by_cases h : a.act g w ∈ s <;> simp [Set.indicator,h,hx]

end
end Microstates.StripAction
