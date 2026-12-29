import Microstates.Jung
import Microstates.CoarsePacking
namespace Microstates.JungPacking
open CoarseAction CoarseIsometry
open scoped ComplexOrder GaussianPacking
open TracialAction RowOrbit JointLift QuadraticVariation FreeConjugation PackingReduction
open MeasureTheory ProbabilityTheory Filter Topology MatrixTuple MicrostateProfile UniformLift

variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : A →ₚ[ℂ] ℂ) {n m : ℕ} {X : Fin n → A} {S : ℕ → A} {C : ℝ}

theorem rank_bound
    (hτ : φ 1 = 1) (hfaith : Function.Injective (embed φ))
    (hne : Approximable φ.toLinearMap X (Jung.cutoff X))
    (hw : ∀ j, WickChain.Standard φ.toLinearMap (S j))
    (htr : ∀ a b, φ (a*b) = φ (b*a))
    (B : Option ℕ → StarSubalgebra ℂ A)
    (hf : Free φ.toLinearMap B) (hs : ∀ i : ℕ, S i ∈ B (some i))
    (hx : ∀ i, X i ∈ B none) (hxs : ∀ i, IsSelfAdjoint (X i))
    (hsall : ∀ j, IsSelfAdjoint (S j))
    (U : coarse φ X n →L[ℂ] coarse φ X m) (hu : CoarseSupport.RightMatrix U) :
    ∃ e : coarse φ X m ≃ₗᵢ[ℂ] firstSpace φ X (fun j : Fin m => S j),
      (∀ p, (e (basic φ X p) : φ.GNS) = noise φ X (fun j : Fin m => S j) p) ∧
      ∀ (Y : ℝ → Fin n → A), 0 ≤ C →
        quadratic φ X Y (fun i => realize e (CoarseSupport.rows U i)) C →
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ w, φ (word (Y ε) w) = φ (word X w)) →
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j, Y ε j ∈ GeneratedCore.generated φ X S) →
        CoarseSupport.rank U ≤ Jung.deltaZero φ.toLinearMap X hne := by
  rw [Jung.deltaZero_eq]
  exact CoarsePacking.rank_bound φ hτ hfaith (Jung.cutoff_ge X) (Jung.cutoff_lt X)
    hne hw htr B hf hs hx hxs hsall U hu

end Microstates.JungPacking
