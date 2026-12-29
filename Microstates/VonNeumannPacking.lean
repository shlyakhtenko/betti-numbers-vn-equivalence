import Microstates.GeneratedPacking
import Microstates.GeneratedCore
import Microstates.LawNorm

/-! Packing with von Neumann generation and a cutoff on the original tuple. -/
namespace Microstates.VonNeumannPacking
open scoped ComplexOrder GaussianPacking
open TracialAction RowOrbit JointLift QuadraticVariation FreeConjugation PackingReduction
open MeasureTheory ProbabilityTheory Filter Topology MatrixTuple MicrostateProfile UniformLift

variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : A →ₚ[ℂ] ℂ) {n m : ℕ} {X : Fin n → A} {S : ℕ → A} {R C : ℝ}
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {μ : ∀ N, Measure (Ω N)}
    {Z : ∀ N, Ω N → ℕ → selfAdjoint (Mat N)}

theorem bound [∀ N, IsProbabilityMeasure (μ N)]
    (hτ : φ 1 = 1) (hfaith : Function.Injective (embed φ))
    (hR : 0 ≤ R) (hcut : ∀ j, ‖X j‖ < R) (hne : Approximable φ.toLinearMap X R)
    (hH : ∀ N, HasLaw (first Z m N) (SmallBall.scaledGaussian (Space m N) N) (μ N))
    (hlikely : Likely φ.toLinearMap X S R μ Z)
    (htr : ∀ a b, φ (a*b) = φ (b*a))
    (B : Option (Fin m) → StarSubalgebra ℂ A)
    (hf : Free φ.toLinearMap B) (hs : ∀ i : Fin m, S i ∈ B (some i))
    (hz : ∀ i : Fin m, φ (S i) = 0) (hv : ∀ i : Fin m, φ (S i * S i) = 1)
    (hx : ∀ i, X i ∈ B none) (hxs : ∀ i, IsSelfAdjoint (X i))
    (hsall : ∀ j, IsSelfAdjoint (S j))
    (V : Fin n → φ.GNS)
    (hV : ∀ i, V i ∈ bimodule φ htr X (fun j : Fin m => embed φ (S j)))
    (Y : ℝ → Fin n → A) (hC : 0 ≤ C) (hy : quadratic φ X Y V C)
    (hlaw : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ w, φ (word (Y ε) w) = φ (word X w))
    (hgen : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j, Y ε j ∈ GeneratedCore.generated φ X S) :
    (∑ i : Fin m, ‖(bimodule φ htr X V).starProjection (embed φ (S i))‖^2) ≤
      MicrostateProfile.dimension φ.toLinearMap X R := by
  refine GeneratedPacking.bound φ hτ hR hne hH hlikely htr B hf hs hz hv hx hxs hsall
    V hV Y hC hy hlaw ?_
  filter_upwards [hy, hlaw, hgen] with ε hε hl hg
  intro j
  refine ⟨?_, GeneratedCore.mem hxs hsall (hg j)⟩
  rw [LawNorm.tuple hτ htr hfaith hxs (fun k => (hε k).1) hl j]
  exact hcut j

end Microstates.VonNeumannPacking
