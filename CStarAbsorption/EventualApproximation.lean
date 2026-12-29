import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Tactic

/-! # Eventual approximation by varying subsets -/
namespace CStarAbsorption
open Filter
open scoped Topology
variable {I X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]

def EventuallyApproximable (S : I → Set X) (l : Filter I) (x : X) : Prop :=
  ∀ ε > 0, ∀ᶠ i in l, ∃ y ∈ S i, dist y x < ε

theorem eventuallyApproximable_isClosed (S : I → Set X) (l : Filter I) :
    IsClosed {x | EventuallyApproximable S l x} := by
  apply closure_subset_iff_isClosed.mp
  intro x hx ε hε
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx (ε / 2) (by linarith)
  filter_upwards [hy (ε / 2) (by linarith)] with i hi
  obtain ⟨z, hz, hzy⟩ := hi
  refine ⟨z, hz, ?_⟩
  have h := dist_triangle z y x
  rw [dist_comm y x] at h
  linarith

theorem eventuallyApproximable_map (S : I → Set X) (T : I → Set Y) (l : Filter I)
    (f : X → Y) (x : X) (hf : ContinuousAt f x)
    (hmap : ∀ i a, a ∈ S i → f a ∈ T i) (hx : EventuallyApproximable S l x) :
    EventuallyApproximable T l (f x) := by
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hf ε hε
  filter_upwards [hx δ hδ] with i hi
  obtain ⟨a, ha, hax⟩ := hi
  exact ⟨f a, hmap i a ha, hd hax⟩

theorem eventuallyApproximable_map₂ (S : I → Set X) (T : I → Set Y) (V : I → Set Z)
    (l : Filter I) (f : X × Y → Z) (x : X) (y : Y) (hf : ContinuousAt f (x, y))
    (hmap : ∀ i a b, a ∈ S i → b ∈ T i → f (a, b) ∈ V i)
    (hx : EventuallyApproximable S l x) (hy : EventuallyApproximable T l y) :
    EventuallyApproximable V l (f (x, y)) := by
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hf ε hε
  filter_upwards [hx δ hδ, hy δ hδ] with i hi hj
  obtain ⟨a, ha, hax⟩ := hi
  obtain ⟨b, hb, hby⟩ := hj
  refine ⟨f (a, b), hmap i a b ha hb, hd ?_⟩
  simpa only [Prod.dist_eq, max_lt_iff] using And.intro hax hby

theorem eventuallyApproximable_of_tendsto (S : I → Set X) (l : Filter I)
    (a : I → X) (x : X) (ha : ∀ i, a i ∈ S i) (hx : Tendsto a l (𝓝 x)) :
    EventuallyApproximable S l x := by
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hx ε hε] with i hi
  exact ⟨a i, ha i, hi⟩

end CStarAbsorption
