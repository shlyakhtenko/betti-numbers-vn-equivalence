import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Constructions.UnitInterval

namespace Microstates.VertexLabels
open MeasureTheory ProbabilityTheory Set Filter
open scoped unitInterval ENNReal Topology
noncomputable section

abbrev law (G : Type) := Measure.infinitePi (fun _ : G => (volume : Measure I))

variable {G : Type}

theorem shift [Group G] (g : G) :
    MeasurePreserving (fun u x => u (x*g)) (law G) (law G) := by
  refine ⟨measurable_pi_lambda _ (fun x => measurable_pi_apply _),?_⟩
  exact Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : G => (volume : Measure I)) (Equiv.mulRight g).injective

theorem marked (x : G) (p : I) :
    law G {u | u x ≤ p} = ENNReal.ofReal p := by
  have e := (measurePreserving_eval_infinitePi (fun _ : G => (volume : Measure I)) x).measure_preimage
    (measurableSet_Iic (a := p)).nullMeasurableSet
  exact e.trans (unitInterval.volume_Iic p)

theorem exists_mark [Infinite G] (p : I) (hp : 0 < (p : ℝ)) :
    ∀ᵐ u ∂law G, ∃ x, u x ≤ p := by
  have ht : ENNReal.ofReal (1 - (p : ℝ)) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith [p.property.2]) |>.mpr (by linarith)
  rw [ae_iff]
  apply le_zero_iff.mp
  refine ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ht) ?_
  filter_upwards with n
  obtain ⟨s,hs⟩ := Infinite.exists_subset_card_eq G n
  refine (measure_mono (t := (s : Set G).pi (fun _ => Ioi p)) ?_).trans ?_
  · intro u hu x _
    exact lt_of_not_ge (fun h => hu ⟨x,h⟩)
  · rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_Ioi)]
    simp [unitInterval.volume_Ioi,hs]

theorem distinct {x y : G} (h : x ≠ y) : law G {u | u x = u y} = 0 := by
  have hi : iIndepFun (fun i (u : G → I) => u i) (law G) :=
    iIndepFun_infinitePi (X := fun (_ : G) (t : I) => t)
      (P := fun _ : G => (volume : Measure I)) (fun _ => measurable_id)
  have he := (hi.indepFun h).map_prod_eq_prod_map_map
    (measurable_pi_apply x).aemeasurable (measurable_pi_apply y).aemeasurable
  have hm (z : G) : (law G).map (fun u => u z) = volume :=
    (measurePreserving_eval_infinitePi (fun _ : G => (volume : Measure I)) z).map_eq
  rw [hm,hm] at he
  let D := {v : I × I | v.1 = v.2}
  have hd : MeasurableSet D := measurableSet_eq_fun measurable_fst measurable_snd
  change law G ((fun u : G → I => (u x,u y)) ⁻¹' D) = 0
  rw [← Measure.map_apply (by fun_prop) hd,he,Measure.prod_apply hd]
  have e (t : I) : Prod.mk t ⁻¹' D = {t} := by ext; simp [D,eq_comm]
  simp [e]

end
end Microstates.VertexLabels
