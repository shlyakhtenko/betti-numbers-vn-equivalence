import CStarAbsorption.CAAPRelativeMonotonicity
import CStarAbsorption.RelativeVectorAAP

/-! Scalar implementation imposes no extra restriction on finite-set approximation. -/
namespace CStarAbsorption

variable {B : Type*} [CStarAlgebra B]

theorem relativeNormCAAP_scalarImplementation (τ : B → ℂ)
    (A Q : StarSubalgebra ℂ B) (h : RelativeNormCAAP τ A Q) :
    RelativeNormCAAPWithImplementation τ A Q ⊥ := by
  intro F hF hFA z η ε κ hη hε hκ
  obtain ⟨α, ht, hf, hc, hb⟩ := h F hF hFA z η ε hη hε
  refine ⟨α, 1, ht, hf, hc, hb, by simp, by simp, by simpa using hκ, ?_⟩
  intro a ha
  obtain ⟨c, rfl⟩ := (StarSubalgebra.mem_bot.mp ha)
  simpa using AlgHomClass.commutes α c

theorem relativeNormCAAP_scalarImplementation_iff (τ : B → ℂ)
    (A Q : StarSubalgebra ℂ B) :
    RelativeNormCAAPWithImplementation τ A Q ⊥ ↔ RelativeNormCAAP τ A Q := by
  constructor
  · intro h F hF hFA z η ε hη hε
    obtain ⟨α, U, ht, hf, hc, hb, _⟩ := h F hF hFA z η ε 1 hη hε zero_lt_one
    exact ⟨α, ht, hf, hc, hb⟩
  · exact relativeNormCAAP_scalarImplementation τ A Q

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem relativeVectorAAP_scalarImplementation (Ω : H)
    (M N Q : StarSubalgebra ℂ (H →L[ℂ] H)) (h : RelativeVectorAAP Ω M N Q) :
    RelativeVectorAAPWithImplementation Ω M N Q ⊥ := by
  intro F hF hFN z η ε κ hη hε hκ
  obtain ⟨α, hn, ht, hf, hc, hb⟩ := h F hF hFN z η ε hη hε
  refine ⟨α, 1, hn, ht, hf, hc, hb, by simp, by simp, by simpa using hκ, ?_⟩
  intro a ha
  obtain ⟨c, hc⟩ := StarSubalgebra.mem_bot.mp ha
  have he : a = algebraMap ℂ M c := Subtype.ext hc.symm
  rw [he]
  simpa using AlgHomClass.commutes α c

theorem relativeVectorAAP_scalarImplementation_iff (Ω : H)
    (M N Q : StarSubalgebra ℂ (H →L[ℂ] H)) :
    RelativeVectorAAPWithImplementation Ω M N Q ⊥ ↔ RelativeVectorAAP Ω M N Q :=
  ⟨relativeVectorAAPWithImplementation_forget, relativeVectorAAP_scalarImplementation Ω M N Q⟩

end CStarAbsorption
