import Microstates.FreeConjugation
import Microstates.StepIsometry

/-! Conditional covariance of free increments from alternating centered words. -/
namespace Microstates.IncrementLaw

open FreeConjugation TraceProjection StepIsometry
variable {A I : Type*} [CStarAlgebra A] {τ : A →ₗ[ℂ] ℂ}
  {D : Option I → StarSubalgebra ℂ A} {x y d e : A}

theorem factor {i : Option I} (h1 : τ 1 = 1) (hf : Free τ D)
    (hx : Reduced τ D i x) (hi : i ≠ none) (hd : d ∈ D none) : τ (d * x) = 0 := by
  have hm : d - τ d • (1 : A) ∈ D none := sub_mem hd ((D none).smul_mem (D none).one_mem _)
  have he := hf (Reduced.cons hm (by simp [h1]) (Ne.symm hi) hx)
  simpa [sub_mul, hf hx] using he

theorem mixed {i : I} (h1 : τ 1 = 1) (hf : Free τ D)
    (hx : x ∈ D (some i)) (hd : d ∈ D none) : τ (d * x) = τ x * τ d := by
  have hm : x - τ x • (1 : A) ∈ D (some i) :=
    sub_mem hx ((D (some i)).smul_mem (D (some i)).one_mem _)
  have he := factor h1 hf (Reduced.single hm (by simp [h1])) (by simp) hd
  simpa [mul_sub, mul_smul_comm, sub_eq_zero] using he

theorem covariance {i j : I} (ht : FaithfulTrace τ) (hf : Free τ D)
    (hx : x ∈ D (some i)) (hy : y ∈ D (some j)) (tx : τ x = 0) (ty : τ y = 0)
    (hd : d ∈ D none) (he : e ∈ D none) :
    τ (star x * d * y * e) = τ (star x * y) * τ d * τ e := by
  have hx' : star x ∈ D (some i) := star_mem hx
  have tx' : τ (star x) = 0 := by rw [ht.star_eq, tx, star_zero]
  have hm : d - τ d • (1 : A) ∈ D none := sub_mem hd ((D none).smul_mem (D none).one_mem _)
  have hz : τ (star x * (d - τ d • (1 : A)) * y * e) = 0 := by
    rw [ht.trace _ e, mul_assoc (star x)]
    exact factor ht.one hf (Reduced.cons hx' tx' (by simp)
      (Reduced.cons hm (by simp [ht.one]) (by simp) (Reduced.single hy ty))) (by simp) he
  have hxy : τ (star x * y * e) = τ (star x * y) * τ e := by
    rw [ht.trace _ e]
    by_cases hij : i = j
    · subst j
      exact mixed ht.one hf (mul_mem hx' hy) he
    · have hr := Reduced.cons hx' tx' (by simpa using hij) (Reduced.single hy ty)
      rw [factor ht.one hf hr (by simp) he, hf hr, zero_mul]
  simp only [mul_sub, mul_smul_comm, mul_one, sub_mul, smul_mul_assoc, map_sub, map_smul,
    smul_eq_mul, hxy] at hz
  rw [sub_eq_zero.mp hz]
  ring

/-- The first two moments and freeness of increments over each time interval. -/
structure Law (τ : A →ₗ[ℂ] ℂ) (W : ℝ → StarSubalgebra ℂ A) (S : ℝ → I → A) : Prop where
  mono : Monotone W
  adapted : Adapted W S
  free : ∀ a b : ℝ, 0 ≤ a → a ≤ b → ∃ C : Option I → StarSubalgebra ℂ A,
    C none = W a ∧ Free τ C ∧ ∀ i, S b i - S a i ∈ C (some i)
  centered : ∀ a b : ℝ, 0 ≤ a → a ≤ b → ∀ i, τ (S b i - S a i) = 0
  variance : ∀ a b : ℝ, 0 ≤ a → a ≤ b → ∀ i,
    τ (star (S b i - S a i) * (S b i - S a i)) = ((b - a : ℝ) : ℂ)

theorem increments [DecidableEq I] {W : ℝ → StarSubalgebra ℂ A} {S : ℝ → I → A}
    (ht : FaithfulTrace τ) (h : Law τ W S) : Increments τ W S := by
  refine ⟨h.mono, h.adapted, ?_, ?_⟩
  · intro i a b ha hab c hc
    obtain ⟨C,hC,hf,hmem⟩ := h.free a b ha hab
    rw [← hC] at hc
    exact factor ht.one hf (Reduced.single (hmem i) (h.centered a b ha hab i)) (by simp) hc
  · intro a b ha hab i j c hc z hz
    obtain ⟨C,hC,hf,hmem⟩ := h.free a b ha hab
    rw [← hC] at hc hz
    have h0 := h.centered a b ha hab
    rw [covariance ht hf (hmem i) (hmem j) (h0 i) (h0 j) hc hz]
    split
    · next hijeq => subst j; rw [h.variance a b ha hab i]
    · next hij =>
      rw [hf (Reduced.cons (star_mem (hmem i)) (by rw [ht.star_eq, h0, star_zero])
        (by simpa using hij) (Reduced.single (hmem j) (h0 j))), zero_mul, zero_mul]

end Microstates.IncrementLaw
