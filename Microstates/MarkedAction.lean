import Microstates.VertexLabels
import Microstates.CutAction

namespace Microstates.MarkedAction
open MeasureTheory Set VertexLabels
open scoped unitInterval ENNReal
noncomputable section
variable {Ω G : Type} [MeasurableSpace Ω] [Group G]
    (a : CutAction.Data G Ω) [IsProbabilityMeasure a.μ]

def extend : CutAction.Data G (Ω × (G → I)) where
  μ := a.μ.prod (law G)
  act g := Prod.map (a.act g) (fun u x => u (x*g))
  act_one := by
    rintro ⟨ω,u⟩
    simp [a.act_one]
  act_mul := by
    rintro g h ⟨ω,u⟩
    simp [a.act_mul,mul_assoc]
  preserves g := (a.preserves g).prod (shift g)
  S _ := univ
  meas _ := MeasurableSet.univ
  mass _ := measure_univ
  cov _ _ := rfl

instance : IsProbabilityMeasure (extend a).μ := by
  change IsProbabilityMeasure (a.μ.prod (law G))
  infer_instance

theorem first : MeasurePreserving Prod.fst (extend a).μ a.μ :=
  measurePreserving_fst (ν := law G)

theorem second : MeasurePreserving Prod.snd (extend a).μ (law G) :=
  measurePreserving_snd (μ := a.μ)

theorem marked (x : G) (p : I) :
    (extend a).μ {ω | ω.2 x ≤ p} = ENNReal.ofReal p := by
  have hm : MeasurableSet {u : G → I | u x ≤ p} :=
    measurableSet_le (measurable_pi_apply x) measurable_const
  exact ((second a).measure_preimage hm.nullMeasurableSet).trans (VertexLabels.marked x p)

theorem exists_mark [Infinite G] (p : I) (hp : 0 < (p : ℝ)) :
    ∀ᵐ ω ∂(extend a).μ, ∃ x, ω.2 x ≤ p :=
  (second a).quasiMeasurePreserving.ae (VertexLabels.exists_mark p hp)

theorem distinct {x y : G} (h : x ≠ y) : ∀ᵐ ω ∂(extend a).μ, ω.2 x ≠ ω.2 y := by
  have hn : ∀ᵐ u ∂law G, u x ≠ u y := by
    rw [ae_iff]
    simpa only [not_not] using VertexLabels.distinct h
  exact (second a).quasiMeasurePreserving.ae hn

end
end Microstates.MarkedAction
