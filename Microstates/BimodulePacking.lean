import Microstates.RowOrbit

namespace Microstates.BimodulePacking
open scoped ComplexOrder
open ComplexRows TracialAction RowOrbit
attribute [local instance] GNSPacking.realGNS
open AlgebraAction FreeConjugation RealPolynomial
open PolynomialAction RowTest PackingReduction
open MeasureTheory ProbabilityTheory Filter Topology MatrixTuple MicrostateProfile
  GaussianPacking UniformLift

variable {n ℓ : ℕ} {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : A →ₚ[ℂ] ℂ) {X : Fin n → A} {S : ℕ → A} {R L C : ℝ}
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)}
    {Z : ∀ N, Ω N → ℕ → selfAdjoint (Mat N)}

/-- Lower estimate in terms of the projection onto the closed complex bimodule. -/
theorem projection_bound [∀ N, IsProbabilityMeasure (μ N)] (Q : ℝ → Family n ℓ)
    (hτ : φ.toLinearMap 1 = 1) (hR : 0 ≤ R) (hne : Approximable φ.toLinearMap X R)
    (hH : ∀ N, HasLaw (first Z ℓ N) (SmallBall.scaledGaussian (Space ℓ N) N) (μ N))
    (hL : 0 ≤ L) (hC : 0 < C + 4) (hlikely : Likely φ.toLinearMap X S R μ Z)
    (hlift : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i,
      SequentialLift φ.toLinearMap X S R Z (fun N x ω => Q ε N x (first Z ℓ N ω)) L C ε i)
    (htr : ∀ a b, φ.toLinearMap (a*b) = φ.toLinearMap (b*a))
    (B : Option (Fin ℓ) → StarSubalgebra ℂ A)
    (hf : Free φ.toLinearMap B) (hs : ∀ i : Fin ℓ, S i ∈ B (some i))
    (hz : ∀ i : Fin ℓ, φ.toLinearMap (S i) = 0) (hv : ∀ i : Fin ℓ, φ.toLinearMap (S i * S i) = 1)
    (hx : ∀ i, X i ∈ B none) (hxs : ∀ i, IsSelfAdjoint (X i))
    (hss : ∀ i : Fin ℓ, IsSelfAdjoint (S i))
    (P : ℝ → List (Term n ℓ n)) (hp : ∀ ε, real (P ε))
    (hP : ∀ᶠ ε in 𝓝[>] (0 : ℝ), represents (P ε) (Q ε))
    (V : Fin n → φ.GNS)
    (ht : Tendsto (fun ε i => embed φ (act X (P ε) (fun j => S j.val) i))
      (𝓝[>] (0 : ℝ)) (𝓝 V))
    : (∑ i : Fin ℓ, ‖(bimodule φ htr X V).starProjection (embed φ (S i))‖^2) ≤
      MicrostateProfile.dimension φ.toLinearMap X R := by
  have h := GNSPacking.dimension_le φ Q hτ hR hne hH hL hC hlikely hlift htr B hf hs hz hv
    hx hxs hss P hp hP V ht
  refine le_trans (le_of_eq ?_) h
  unfold RowDimension.dimension
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := projection_eq φ X V htr (hss i) hxs
    (u := fun ε => act X (P ε) (fun j => S j.val))
    (fun ε => hp ε X _ hxs hss) ht
  have hm := row_eq φ htr X V hxs
  rw [← he]
  have eq (D E : Submodule ℂ φ.GNS) [D.HasOrthogonalProjection] [E.HasOrthogonalProjection]
      (h : D = E) : D.starProjection = E.starProjection := by subst E; rfl
  rw [eq _ _ hm]

end Microstates.BimodulePacking
