import CStarAbsorption.NormCAAP

/-! Relative norm approximation persists on smaller fixed subalgebras. -/
namespace CStarAbsorption
variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
  [StarRing B] [StarModule ℂ B] [ContinuousStar B]

theorem relativeNormCAAP_mono_fixed {τ : B → ℂ} {A Q R : StarSubalgebra ℂ B}
    (h : RelativeNormCAAP τ A Q) (hRQ : R ≤ Q) : RelativeNormCAAP τ A R :=
  fun F hF hFA z η ε hη hε =>
    match h F hF hFA z η ε hη hε with
    | ⟨α, htrace, hfix, hclose, hhit⟩ =>
      ⟨α, htrace, fun a ha => hfix (hRQ ha), hclose, hhit⟩

theorem relativeNormCAAPWithImplementation_mono_fixed {τ : B → ℂ}
    {A Q R E : StarSubalgebra ℂ B}
    (h : RelativeNormCAAPWithImplementation τ A Q E) (hRQ : R ≤ Q) :
    RelativeNormCAAPWithImplementation τ A R E :=
  fun F hF hFA z η ε κ hη hε hκ =>
    match h F hF hFA z η ε κ hη hε hκ with
    | ⟨α, U, htrace, hfix, hclose, hhit, hU, hU', hκ', hinner⟩ =>
      ⟨α, U, htrace, fun a ha => hfix (hRQ ha), hclose, hhit, hU, hU', hκ', hinner⟩

end CStarAbsorption
