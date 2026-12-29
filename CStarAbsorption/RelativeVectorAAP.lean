import CStarAbsorption.SpatialWeakContinuity

/-! Relative finite-set AAP for concrete von Neumann algebras and a vector state. -/
namespace CStarAbsorption
open Filter
open scoped Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def OperatorWOTContinuous (M : StarSubalgebra ℂ (H →L[ℂ] H)) (f : M → M) : Prop :=
  Continuous (fun x : {T : H →WOT[ℂ] H // T.toCLM ∈ M} =>
    ContinuousLinearMapWOT.ofCLM (f ⟨x.val.toCLM, x.property⟩).val)

def RelativeVectorAAP (Ω : H) (M N Q : StarSubalgebra ℂ (H →L[ℂ] H)) : Prop :=
  ∀ (F : Set M), F.Finite → (∀ a ∈ F, a.val ∈ N) →
    ∀ (z : M) (η ε : ℝ), 0 < η → 0 < ε →
      ∃ α : M ≃⋆ₐ[ℂ] M, OperatorWOTContinuous M α ∧
        (∀ a, inner ℂ Ω ((α a).val Ω) = inner ℂ Ω (a.val Ω)) ∧
        (∀ a : M, a.val ∈ Q → α a = a) ∧
        (∀ a ∈ F, ‖((α a).val - a.val) Ω‖ < η) ∧
        ∃ b : M, b.val ∈ N ∧ ‖((α b).val - z.val) Ω‖ < ε

def RelativeVectorAAPWithImplementation (Ω : H)
    (M N Q E : StarSubalgebra ℂ (H →L[ℂ] H)) : Prop :=
  ∀ (F : Set M), F.Finite → (∀ a ∈ F, a.val ∈ N) →
    ∀ (z : M) (η ε κ : ℝ), 0 < η → 0 < ε → 0 < κ →
      ∃ α : M ≃⋆ₐ[ℂ] M, ∃ U : M, OperatorWOTContinuous M α ∧
        (∀ a, inner ℂ Ω ((α a).val Ω) = inner ℂ Ω (a.val Ω)) ∧
        (∀ a : M, a.val ∈ Q → α a = a) ∧
        (∀ a ∈ F, ‖((α a).val - a.val) Ω‖ < η) ∧
        (∃ b : M, b.val ∈ N ∧ ‖((α b).val - z.val) Ω‖ < ε) ∧
        star U * U = 1 ∧ U * star U = 1 ∧ ‖U - 1‖ < κ ∧
        ∀ a : M, a.val ∈ E → α a = U * a * star U

theorem relativeVectorAAP_mono_fixed {Ω : H}
    {M N Q R : StarSubalgebra ℂ (H →L[ℂ] H)}
    (h : RelativeVectorAAP Ω M N Q) (hRQ : R ≤ Q) : RelativeVectorAAP Ω M N R :=
  fun F hF hFN z η ε hη hε => match h F hF hFN z η ε hη hε with
  | ⟨α, hn, hs, hf, hc, hh⟩ => ⟨α, hn, hs, fun a ha => hf a (hRQ ha), hc, hh⟩

theorem relativeVectorAAPWithImplementation_mono_fixed {Ω : H}
    {M N Q R E : StarSubalgebra ℂ (H →L[ℂ] H)}
    (h : RelativeVectorAAPWithImplementation Ω M N Q E) (hRQ : R ≤ Q) :
    RelativeVectorAAPWithImplementation Ω M N R E :=
  fun F hF hFN z η ε κ hη hε hκ => match h F hF hFN z η ε κ hη hε hκ with
  | ⟨α, U, hn, hs, hf, hc, hh, hU, hU', hsmall, hi⟩ =>
    ⟨α, U, hn, hs, fun a ha => hf a (hRQ ha), hc, hh, hU, hU', hsmall, hi⟩

theorem relativeVectorAAPWithImplementation_forget {Ω : H}
    {M N Q E : StarSubalgebra ℂ (H →L[ℂ] H)}
    (h : RelativeVectorAAPWithImplementation Ω M N Q E) : RelativeVectorAAP Ω M N Q :=
  fun F hF hFN z η ε hη hε => match h F hF hFN z η ε 1 hη hε zero_lt_one with
  | ⟨α, _, hn, hs, hf, hc, hh, _⟩ => ⟨α, hn, hs, hf, hc, hh⟩

end CStarAbsorption
