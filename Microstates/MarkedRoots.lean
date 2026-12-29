import Microstates.RootCharge
import Microstates.MarkedAction
import Microstates.MarkHeight

namespace Microstates.MarkedRoots
open scoped unitInterval
open MeasureTheory Examples Set ForestRoot
open scoped ENNReal
variable {Ω G : Type} [MeasurableSpace Ω] [Countable G] [Group G]
    (a : CutAction.Data G Ω) [IsProbabilityMeasure a.μ]
    (T : Ω → SimpleGraph G) (ht : ∀ ω, (T ω).IsTree)
    (hm : ∀ x y, MeasurableSet {ω | (T ω).Adj x y})
    (hc : ∀ ω x y k, (T (a.act k ω)).Adj x y ↔ (T ω).Adj (x*k) (y*k))

include ht hm hc in
theorem exists_roots [Infinite G] (h : Vanishes G) (p : I) (hp : 0 < (p : ℝ)) :
    ∃ r : Ω × (G → I) → G → G,
      (∀ x y, MeasurableSet {ω | r ω x = y}) ∧
      (∀ ω x k, r ((MarkedAction.extend a).act k ω) x * k = r ω (x*k)) ∧
      ∀ x y, (MarkedAction.extend a).μ {ω | (T ω.1).Adj x y ∧ r ω x ≠ r ω y} ≤
        ENNReal.ofReal p + ENNReal.ofReal p := by
  let b := MarkedAction.extend a
  let U : Ω × (G → I) → SimpleGraph G := fun ω => T ω.1
  let M : Ω × (G → I) → G → Prop := fun ω x => ω.2 x ≤ p
  have em (x : G) : Measurable (fun ω : Ω × (G → I) => ω.2 x) :=
    (measurable_pi_apply x).comp measurable_snd
  have mm (x) : MeasurableSet {ω | M ω x} := measurableSet_le (em x) measurable_const
  have mc (ω x k) : M (b.act k ω) x ↔ M ω (x*k) := Iff.rfl
  have um (x y) : MeasurableSet {ω | (U ω).Adj x y} := measurable_fst (hm x y)
  have uc (ω x y k) : (U (b.act k ω)).Adj x y ↔ (U ω).Adj (x*k) (y*k) := hc ω.1 x y k
  have ut (ω) : (U ω).Connected := (ht ω.1).connected
  let d := MarkHeight.level U M ut
  have dm := MarkHeight.measurable_level U M um mm ut
  have dc := MarkHeight.shift b U M uc mc ut
  obtain ⟨s⟩ := Descent.choose b U d um uc dm dc (MarkHeight.lower U M ut)
  refine ⟨root s,ForestRoot.measurable s dm,ForestRoot.shift s dc,?_⟩
  have hd : b.μ {ω | d ω 1 = 0} ≤ ENNReal.ofReal p := by
    rw [← MarkedAction.marked a (1 : G) p]
    apply measure_mono_ae
    filter_upwards [MarkedAction.exists_mark a p hp] with ω hw he
    exact ((MarkHeight.zero U M ut ω 1).mp he).resolve_right (not_not.mpr hw)
  intro x y
  by_cases he : x = y
  · simp [he]
  have hb := RootCharge.oriented b U (fun ω => ht ω.1) um uc dm dc s h
  have h1 := hb (fun ω u v => ω.2 u < ω.2 v)
    (fun u v => measurableSet_lt (em u) (em v)) (fun _ _ _ _ => Iff.rfl)
    (fun _ _ _ => lt_asymm) x y
  have h2 := hb (fun ω u v => ω.2 v < ω.2 u)
    (fun u v => measurableSet_lt (em v) (em u)) (fun _ _ _ _ => Iff.rfl)
    (fun _ _ _ => lt_asymm) x y
  refine le_trans ?_ (add_le_add (h1.trans hd) (h2.trans hd))
  refine le_trans (measure_mono_ae ?_) (measure_union_le _ _)
  filter_upwards [MarkedAction.distinct a he] with ω hn e
  exact (lt_or_gt_of_ne hn).imp (fun hh => ⟨e.1,e.2,hh⟩) (fun hh => ⟨e.1,e.2,hh⟩)

end Microstates.MarkedRoots
