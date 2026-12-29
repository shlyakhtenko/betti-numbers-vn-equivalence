import Microstates.ProductPacking
import Microstates.CyclicRecursion

namespace Microstates.RecursionPacking
open scoped ComplexOrder GaussianPacking
open TracialAction RowOrbit JointLift QuadraticVariation FreeConjugation PackingReduction
open MeasureTheory ProbabilityTheory Filter Topology MatrixTuple MicrostateProfile UniformLift

variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : A →ₚ[ℂ] ℂ) {n m : ℕ} {X : Fin n → A} {S : ℕ → A} {R C : ℝ}

theorem bound
    (hτ : φ 1 = 1) (hfaith : Function.Injective (embed φ))
    (hR : 16 ≤ R) (hcut : ∀ j, ‖X j‖ < R) (hne : Approximable φ.toLinearMap X R)
    (hg : CyclicRecursion.matrixRule n) (hsc : CyclicRecursion.semicircularRule φ X S)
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
  exact ProductPacking.bound φ hτ hfaith hR hcut hne
    (RecursiveProducts.factorization hτ (CyclicRecursion.gaussian hg)
      (CyclicRecursion.free htr hsc)) htr B hf hs hz hv hx hxs hsall V hV Y hC hy hlaw hgen

end Microstates.RecursionPacking
