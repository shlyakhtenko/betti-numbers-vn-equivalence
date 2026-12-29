import Microstates.FreeRowPacking
import Microstates.PolynomialRows

namespace Microstates.GNSPacking
open scoped ComplexOrder
open PolynomialRows TracialAction
noncomputable local instance realGNS {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    InnerProductSpace ℝ H := InnerProductSpace.complexToReal

open AlgebraAction FreeConjugation RealPolynomial
open PolynomialAction RowTest PackingReduction
open MeasureTheory ProbabilityTheory Filter Topology MatrixTuple MicrostateProfile
  GaussianPacking UniformLift

variable {n ℓ : ℕ} {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : A →ₚ[ℂ] ℂ) {X : Fin n → A} {S : ℕ → A} {R L C : ℝ}
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)}
    {Z : ∀ N, Ω N → ℕ → selfAdjoint (Mat N)}

noncomputable abbrev rowSpace (X : Fin n → A) (V : Fin n → φ.GNS) :=
  (rows φ X V).topologicalClosure

/-- The tracial GNS construction supplies the Hilbert space and all row tests. -/
theorem dimension_le [∀ N, IsProbabilityMeasure (μ N)] (Q : ℝ → Family n ℓ)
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
    : RowDimension.dimension (rowSpace φ X V) (fun i : Fin ℓ => embed φ (S i)) ≤
      MicrostateProfile.dimension φ.toLinearMap X R := by
  apply FreeRowPacking.dimension_le Q hτ hR hne hH hL hC hlikely hlift
    (rowSpace φ X V) ((embed φ).restrictScalars ℝ) (norm_sq φ) htr B hf hs hz hv hx
    hxs hss P hp hP V ht (fun j : Tests n n ℓ => j.val) (fun j => j.property)
    (fun j => action φ X j.val) (fun j => continuous_action φ X j.val)
    (fun j => action_embed φ htr X j.val)
  exact PolynomialRows.dense φ X V _ (fun i => Submodule.starProjection_apply_mem _ _)

end Microstates.GNSPacking
