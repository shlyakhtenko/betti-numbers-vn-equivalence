import Microstates.RealPolynomial
import Microstates.NoiseCovariance
import Microstates.RowPacking

namespace Microstates.FreeRowPacking
open AlgebraAction FreeConjugation RealPolynomial
open PolynomialAction RowTest PackingReduction
open MeasureTheory ProbabilityTheory Filter Topology MatrixTuple MicrostateProfile
  GaussianPacking UniformLift

variable {n ℓ : ℕ} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    {τ : A →ₗ[ℂ] ℂ} {X : Fin n → A} {S : ℕ → A} {R L C : ℝ}
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)}
    {Z : ∀ N, Ω N → ℕ → selfAdjoint (Mat N)}

/-- The covariance calculation supplies the cost identity directly in the free algebra. -/
theorem dimension_le [∀ N, IsProbabilityMeasure (μ N)] (Q : ℝ → Family n ℓ)
    (hτ : τ 1 = 1) (hR : 0 ≤ R) (hne : Approximable τ X R)
    (hH : ∀ N, HasLaw (first Z ℓ N) (SmallBall.scaledGaussian (Space ℓ N) N) (μ N))
    (hL : 0 ≤ L) (hC : 0 < C + 4) (hlikely : Likely τ X S R μ Z)
    (hlift : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i,
      SequentialLift τ X S R Z (fun N x ω => Q ε N x (first Z ℓ N ω)) L C ε i)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (D : Submodule ℝ H) [D.HasOrthogonalProjection]
    (J : A →ₗ[ℝ] H) (hj : ∀ a, ‖J a‖^2 = (τ (star a * a)).re)
    (htr : ∀ a b, τ (a*b) = τ (b*a))
    (B : Option (Fin ℓ) → StarSubalgebra ℂ A)
    (hf : Free τ B) (hs : ∀ i : Fin ℓ, S i ∈ B (some i))
    (hz : ∀ i : Fin ℓ, τ (S i) = 0) (hv : ∀ i : Fin ℓ, τ (S i * S i) = 1)
    (hx : ∀ i, X i ∈ B none) (hxs : ∀ i, IsSelfAdjoint (X i))
    (hss : ∀ i : Fin ℓ, IsSelfAdjoint (S i))
    (P : ℝ → List (Term n ℓ n)) (hp : ∀ ε, real (P ε))
    (hP : ∀ᶠ ε in 𝓝[>] (0 : ℝ), represents (P ε) (Q ε))
    (V : Fin n → H)
    (ht : Tendsto (fun ε i => J (act X (P ε) (fun j => S j.val) i))
      (𝓝[>] (0 : ℝ)) (𝓝 V))
    {ι : Type*} (U : ι → List (Term n n ℓ)) (hu : ∀ j, real (U j))
    (F : ι → (Fin n → H) → Fin ℓ → H) (hc : ∀ j, Continuous (F j))
    (ha : ∀ j (u : Fin n → A), F j (fun k => J (u k)) = fun i => J (act X (U j) u i))
    (hd : (fun i : Fin ℓ => D.starProjection (J (S i))) ∈ closure (Set.range fun j => F j V)) :
    RowDimension.dimension D (fun i : Fin ℓ => J (S i)) ≤ MicrostateProfile.dimension τ X R := by
  let s : Fin ℓ → A := fun i => S i
  have he (i : Fin ℓ) : ‖J (s i)‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [hj, (hss i).star_eq, hv i]
    simp
  apply RowPacking.dimension_le Q hτ hR hne hH hL hC hlikely hlift D
    (fun i => J (s i)) he _ ht F hc hd U (fun j => represented (hu j)) P hP
  intro j
  filter_upwards with ε
  rw [ha]
  exact NoiseCovariance.error_eq (S := s) hτ htr hf hs hz hv hx J hj (U j) (P ε)
    (fun i => (hss i).sub (hu j X _ hxs (hp ε X s hxs hss) i))

end Microstates.FreeRowPacking
