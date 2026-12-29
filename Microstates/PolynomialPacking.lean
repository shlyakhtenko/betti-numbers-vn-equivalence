import Microstates.MomentSpace
import Microstates.PackingReduction

namespace Microstates.PolynomialPacking

open MomentSpace ComplexTrace HilbertSchmidt PolynomialAction PackingReduction
open MeasureTheory ProbabilityTheory Filter Topology MatrixTuple MicrostateProfile
  GaussianPacking UniformLift

variable {n ℓ : ℕ} {A : Type*} [Semiring A] [Algebra ℂ A]
    {τ : A →ₗ[ℂ] ℂ} {X : Fin n → A} {S : ℕ → A} {R L C rank : ℝ}
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)}
    {Z : ∀ N, Ω N → ℕ → selfAdjoint (Mat N)}

/-- Only a lower tail estimate for the limiting polynomial moments is needed.
The spectral measure and the uniform matrix bound are obtained internally. -/
theorem rank_le [∀ N, IsProbabilityMeasure (μ N)] (Q : ℝ → Family n ℓ)
    (hτ : τ 1 = 1) (hR : 0 ≤ R) (hne : Approximable τ X R)
    (hH : ∀ N, HasLaw (first Z ℓ N) (SmallBall.scaledGaussian (Space ℓ N) N) (μ N))
    (hL : 0 ≤ L) (hC : 0 < C + 4) (hlikely : Likely τ X S R μ Z)
    (hlift : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i,
      SequentialLift τ X S R Z (fun N x ω => Q ε N x (first Z ℓ N ω)) L C ε i)
    (hq : ∀ d : ℝ, 0 < d → d < rank → ∃ l : ℝ, 0 < l ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ P : List (Term n ℓ n),
        (∀ N x u, evaluate P (matrix x) (incl u) = incl (Q ε N x u)) ∧
        ∀ ν : Measure ℝ, IsFiniteMeasure ν →
          (∀ᵐ t ∂ν, t ∈ Set.Icc 0 (bound R P ^ 2)) →
          (∀ k : ℕ, (∫ t, t^k ∂ν) = MomentSpace.sequence τ X P k) →
          d < ν.real (Set.Ioi (l ^ 2))) :
    rank ≤ dimension τ X R := by
  apply of_gram_moments Q hR hne hH hL hC hlikely hlift
  intro d hd hr
  obtain ⟨l,hl,he⟩ := hq d hd hr
  refine ⟨l,hl,?_⟩
  filter_upwards [he] with ε hε
  obtain ⟨P,hP,ht⟩ := hε
  obtain ⟨ν,hfin,hs,hm,hg,hb⟩ := spectral_measure hτ hR hne P (Q ε) hP
  exact ⟨ν,bound R P,hfin,hg,hs,hb,ht ν hfin hs hm⟩

end Microstates.PolynomialPacking
