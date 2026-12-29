import CStarAbsorption.ApproximationAlgebra
import CStarAbsorption.AsymptoticFixedAlgebra
import Mathlib.Order.Filter.Finite

/-! # Approximation by images and simultaneous finite-set control -/
namespace CStarAbsorption
open Filter
open scoped Topology
variable {I B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
  [StarRing B] [StarModule ℂ B] [ContinuousStar B]

theorem imageApproximation_on_closed_adjoin (α : I → B →⋆ₐ[ℂ] B) (l : Filter I)
    (A : StarSubalgebra ℂ B) (s : Set B)
    (hA : ∀ a ∈ A, Tendsto (fun i => α i a) l (𝓝 a))
    (hs : ∀ a ∈ s, ∃ b : I → B, (∀ i, b i ∈ A) ∧
      Tendsto (fun i => α i (b i)) l (𝓝 a)) :
    ∀ z ∈ (StarAlgebra.adjoin ℂ ((A : Set B) ∪ s)).topologicalClosure,
      EventuallyApproximable (fun i => (A.map (α i) : Set B)) l z := by
  apply eventuallyApproximable_on_closed_adjoin
  intro a ha
  rcases ha with ha | ha
  · exact eventuallyApproximable_of_tendsto _ l (fun i => α i a) a
      (fun i => ⟨a, ha, rfl⟩) (hA a ha)
  · obtain ⟨b, hb, ht⟩ := hs a ha
    exact eventuallyApproximable_of_tendsto _ l (fun i => α i (b i)) a
      (fun i => ⟨b i, hb i, rfl⟩) ht

theorem imageApproximation_finite_choice (α : I → B →⋆ₐ[ℂ] B) (l : Filter I) [l.NeBot]
    (A : StarSubalgebra ℂ B) (F : Set B) (hF : F.Finite)
    (hconv : ∀ a ∈ F, Tendsto (fun i => α i a) l (𝓝 a))
    (z : B) (hz : EventuallyApproximable (fun i => (A.map (α i) : Set B)) l z)
    (P : I → Prop) (hP : ∀ᶠ i in l, P i) (η ε : ℝ) (hη : 0 < η) (hε : 0 < ε) :
    ∃ i, P i ∧ (∀ a ∈ F, ‖α i a - a‖ < η) ∧
      ∃ b ∈ A, ‖α i b - z‖ < ε := by
  have hsmall : ∀ᶠ i in l, ∀ a ∈ F, ‖α i a - a‖ < η := by
    apply hF.eventually_all.mpr
    intro a ha
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp (hconv a ha) η hη
  have hall : ∀ᶠ i in l, P i ∧ (∀ a ∈ F, ‖α i a - a‖ < η) ∧
      ∃ b ∈ A, ‖α i b - z‖ < ε := by
    filter_upwards [hP, hsmall, hz ε hε] with i hi hfi hzi
    obtain ⟨y, ⟨b, hb, rfl⟩, hby⟩ := hzi
    exact ⟨hi, hfi, b, hb, by simpa only [dist_eq_norm] using hby⟩
  exact hall.exists

end CStarAbsorption
