import CStarAbsorption.EventualApproximation
import Mathlib.Topology.Algebra.StarSubalgebra
import Mathlib.Analysis.Normed.Algebra.Basic

/-! # The closed star algebra approximated by a varying family of subalgebras -/
namespace CStarAbsorption
open Filter
open scoped Topology
variable {I B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
  [StarRing B] [StarModule ℂ B] [ContinuousStar B]

def eventualApproximationSubalgebra (S : I → StarSubalgebra ℂ B) (l : Filter I) :
    StarSubalgebra ℂ B where
  carrier := {a | EventuallyApproximable (fun i => (S i : Set B)) l a}
  algebraMap_mem' c := by
    intro ε hε
    exact Eventually.of_forall (fun i => ⟨_, (S i).algebraMap_mem c, by simpa using hε⟩)
  zero_mem' := by
    intro ε hε
    exact Eventually.of_forall (fun i => ⟨0, (S i).zero_mem, by simpa using hε⟩)
  one_mem' := by
    intro ε hε
    exact Eventually.of_forall (fun i => ⟨1, (S i).one_mem, by simpa using hε⟩)
  add_mem' {a b} ha hb :=
    eventuallyApproximable_map₂ _ _ _ l (fun p : B × B => p.1 + p.2) a b
      (continuous_fst.add continuous_snd).continuousAt
      (fun i _ _ hu hv => (S i).add_mem hu hv) ha hb
  mul_mem' {a b} ha hb :=
    eventuallyApproximable_map₂ _ _ _ l (fun p : B × B => p.1 * p.2) a b
      (continuous_fst.mul continuous_snd).continuousAt
      (fun i _ _ hu hv => (S i).mul_mem hu hv) ha hb
  star_mem' {a} ha := eventuallyApproximable_map _ _ l star a continuous_star.continuousAt
    (fun _ _ hb => star_mem hb) ha

theorem eventualApproximationSubalgebra_isClosed (S : I → StarSubalgebra ℂ B) (l : Filter I) :
    IsClosed (eventualApproximationSubalgebra S l : Set B) :=
  eventuallyApproximable_isClosed _ l

theorem eventuallyApproximable_on_closed_adjoin (S : I → StarSubalgebra ℂ B) (l : Filter I)
    (s : Set B) (hs : ∀ a ∈ s, EventuallyApproximable (fun i => (S i : Set B)) l a) :
    ∀ a ∈ (StarAlgebra.adjoin ℂ s).topologicalClosure,
      EventuallyApproximable (fun i => (S i : Set B)) l a := by
  have hle : StarAlgebra.adjoin ℂ s ≤ eventualApproximationSubalgebra S l :=
    StarAlgebra.adjoin_le hs
  exact StarSubalgebra.topologicalClosure_minimal hle
    (eventualApproximationSubalgebra_isClosed S l)

end CStarAbsorption
