import CStarAbsorption.TraceGNSBoundedCompleteness

/-! A separating vector detects zero positive operators in a von Neumann algebra. -/
namespace CStarAbsorption
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem positiveOperator_zero_of_vector_state (T : H →L[ℂ] H) (hT : 0 ≤ T)
    (Ω : H) (hzero : inner ℂ Ω (T Ω) = 0) : T Ω = 0 := by
  have h := positiveOperator_norm_apply_sq_le T hT Ω
  have hz : inner ℂ (T Ω) Ω = 0 := inner_eq_zero_symm.mp hzero
  rw [hz, Complex.zero_re, mul_zero] at h
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg (T Ω)]

theorem separatingVector_positive_eq_zero (M : VonNeumannAlgebra H) (Ω : H)
    (hsep : ∀ T : H →L[ℂ] H, T ∈ M → T Ω = 0 → T = 0)
    (T : H →L[ℂ] H) (hTM : T ∈ M) (hT : 0 ≤ T)
    (hzero : inner ℂ Ω (T Ω) = 0) : T = 0 :=
  hsep T hTM (positiveOperator_zero_of_vector_state T hT Ω hzero)

end CStarAbsorption
