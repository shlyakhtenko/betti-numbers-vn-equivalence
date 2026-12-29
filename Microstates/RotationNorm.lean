import Microstates.RotationGraph
import CStarAbsorption.FaithfulMomentNorm

namespace Microstates.RotationNorm
open CStarAbsorption JointRotation Filter
open scoped ComplexOrder Topology
noncomputable section
variable {A I : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {τ : FaithfulTracialState A} {W : ℝ → StarSubalgebra ℂ A} {S : ℝ → I → A}
    {u : ℝ → I → unitary A}
    (hs : IncrementLaw.Law τ.positiveMap.toLinearMap W S)
    (hu : ∀ t ≥ 0, ∀ i, (u t i : A) ∈ W t)

theorem sum {K : Type} (F : Finset K) {x y : K → A}
    (h : ∀ i, Related τ W S u (x i) (y i)) :
    Related τ W S u (∑ i ∈ F, x i) (∑ i ∈ F, y i) := by
  classical
  induction F using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact base (zero_mem _)
  | insert a s ha ih => rw [Finset.sum_insert ha,Finset.sum_insert ha]; exact (h a).add ih

include hs hu in
theorem norm {x y : A} (h : Related τ W S u x y) : ‖y‖ = ‖x‖ := by
  rcases subsingleton_or_nontrivial A with e|e
  · rw [e.elim x y]
  apply faithfulState_norm_eq_of_square_moments τ
  intro n
  apply Related.trace _ hs hu
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact base (one_mem _)
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul (h.adj.mul h)

include hs hu in
theorem transfer {K : Type} [Nonempty K] [SemilatticeSup K] {f g : K → A}
    (h : ∀ k, Related τ W S u (f k) (g k)) {x : A} (l : Tendsto f atTop (𝓝 x)) :
    ∃ y, Tendsto g atTop (𝓝 y) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp l.cauchySeq ε hε
  refine ⟨N,fun m hm n hn => ?_⟩
  rw [dist_eq_norm,norm hs hu (RotationGraph.sub (h m) (h n)),← dist_eq_norm]
  exact hN m hm n hn

include hs hu in
theorem transfer_sum {K : Type} {f : Finset K → A} {g : K → A}
    (h : ∀ E, Related τ W S u (f E) (∑ k ∈ E, g k)) {x : A} (l : Tendsto f atTop (𝓝 x)) :
    Tendsto (fun E : Finset K => ∑ k ∈ E, g k) atTop (𝓝 (∑' k, g k)) := by
  classical
  have e : Summable g := transfer hs hu (g := fun E => ∑ k ∈ E, g k) h l
  exact e.hasSum

end
end Microstates.RotationNorm
