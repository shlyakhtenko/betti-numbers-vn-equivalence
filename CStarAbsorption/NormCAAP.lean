import CStarAbsorption.ImageApproximation

/-! # Relative norm-CAAP and its approximating-family criterion -/
namespace CStarAbsorption
open Filter
open scoped Topology
variable {I B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
  [StarRing B] [StarModule ℂ B] [ContinuousStar B]

def RelativeNormCAAP (τ : B → ℂ) (A Q : StarSubalgebra ℂ B) : Prop :=
  ∀ (F : Set B), F.Finite → F ⊆ A → ∀ (z : B) (η ε : ℝ), 0 < η → 0 < ε →
    ∃ α : B ≃⋆ₐ[ℂ] B, (∀ b, τ (α b) = τ b) ∧ Set.EqOn α id Q ∧
      (∀ a ∈ F, ‖α a - a‖ < η) ∧ ∃ b ∈ A, ‖α b - z‖ < ε

def RelativeNormCAAPWithImplementation (τ : B → ℂ) (A Q E : StarSubalgebra ℂ B) : Prop :=
  ∀ (F : Set B), F.Finite → F ⊆ A → ∀ (z : B) (η ε κ : ℝ),
    0 < η → 0 < ε → 0 < κ →
    ∃ α : B ≃⋆ₐ[ℂ] B, ∃ U : B,
      (∀ b, τ (α b) = τ b) ∧ Set.EqOn α id Q ∧
      (∀ a ∈ F, ‖α a - a‖ < η) ∧ (∃ b ∈ A, ‖α b - z‖ < ε) ∧
      star U * U = 1 ∧ U * star U = 1 ∧ ‖U - 1‖ < κ ∧
      Set.EqOn α (fun b => U * b * star U) E

theorem relativeNormCAAP_of_approximating_family (τ : B → ℂ)
    (A Q : StarSubalgebra ℂ B) (s : Set B)
    (hgen : (StarAlgebra.adjoin ℂ ((A : Set B) ∪ s)).topologicalClosure = ⊤)
    (l : Filter I) [l.NeBot] (α : I → B ≃⋆ₐ[ℂ] B)
    (htrace : ∀ i b, τ (α i b) = τ b) (hfix : ∀ i, Set.EqOn (α i) id Q)
    (hconv : ∀ a ∈ A, Tendsto (fun i => α i a) l (𝓝 a))
    (hextra : ∀ a ∈ s, ∃ b : I → B, (∀ i, b i ∈ A) ∧
      Tendsto (fun i => α i (b i)) l (𝓝 a)) : RelativeNormCAAP τ A Q := by
  intro F hF hFA z η ε hη hε
  have hz := imageApproximation_on_closed_adjoin (fun i => (α i : B →⋆ₐ[ℂ] B)) l A s
    hconv hextra z (by rw [hgen]; trivial)
  obtain ⟨i, _, hi, hb⟩ := imageApproximation_finite_choice
    (fun i => (α i : B →⋆ₐ[ℂ] B)) l A F hF (fun a ha => hconv a (hFA ha)) z hz
    (fun _ => True) (Eventually.of_forall (fun _ => trivial)) η ε hη hε
  exact ⟨α i, htrace i, hfix i, hi, hb⟩

theorem relativeNormCAAPWithImplementation_of_approximating_family (τ : B → ℂ)
    (A Q E : StarSubalgebra ℂ B) (s : Set B)
    (hgen : (StarAlgebra.adjoin ℂ ((A : Set B) ∪ s)).topologicalClosure = ⊤)
    (l : Filter I) [l.NeBot] (α : I → B ≃⋆ₐ[ℂ] B)
    (htrace : ∀ i b, τ (α i b) = τ b) (hfix : ∀ i, Set.EqOn (α i) id Q)
    (hconv : ∀ a ∈ A, Tendsto (fun i => α i a) l (𝓝 a))
    (hextra : ∀ a ∈ s, ∃ b : I → B, (∀ i, b i ∈ A) ∧
      Tendsto (fun i => α i (b i)) l (𝓝 a))
    (U : I → B) (hU : ∀ i, star (U i) * U i = 1 ∧ U i * star (U i) = 1)
    (hUlim : Tendsto U l (𝓝 1))
    (himpl : ∀ i, Set.EqOn (α i) (fun b => U i * b * star (U i)) E) :
    RelativeNormCAAPWithImplementation τ A Q E := by
  intro F hF hFA z η ε κ hη hε hκ
  have hz := imageApproximation_on_closed_adjoin (fun i => (α i : B →⋆ₐ[ℂ] B)) l A s
    hconv hextra z (by rw [hgen]; trivial)
  have hsmall : ∀ᶠ i in l, ‖U i - 1‖ < κ := by
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp hUlim κ hκ
  obtain ⟨i, hUi, hi, hb⟩ := imageApproximation_finite_choice
    (fun i => (α i : B →⋆ₐ[ℂ] B)) l A F hF (fun a ha => hconv a (hFA ha)) z hz
    (fun i => ‖U i - 1‖ < κ) hsmall η ε hη hε
  exact ⟨α i, U i, htrace i, hfix i, hi, hb, (hU i).1, (hU i).2, hUi, himpl i⟩

end CStarAbsorption
