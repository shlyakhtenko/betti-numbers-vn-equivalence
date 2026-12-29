import Microstates.WickPacking
import Microstates.CoarseSupport

namespace Microstates.CoarsePacking
open CoarseAction CoarseIsometry
open scoped ComplexOrder GaussianPacking
open TracialAction RowOrbit JointLift QuadraticVariation FreeConjugation PackingReduction
open MeasureTheory ProbabilityTheory Filter Topology MatrixTuple MicrostateProfile UniformLift

variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : A →ₚ[ℂ] ℂ) {n m : ℕ} {X : Fin n → A} {S : ℕ → A} {R C : ℝ}

theorem bound
    (hτ : φ 1 = 1) (hfaith : Function.Injective (embed φ))
    (hR : 16 ≤ R) (hcut : ∀ j, ‖X j‖ < R) (hne : Approximable φ.toLinearMap X R)
    (hw : ∀ j, WickChain.Standard φ.toLinearMap (S j))
    (htr : ∀ a b, φ (a*b) = φ (b*a))
    (B : Option ℕ → StarSubalgebra ℂ A)
    (hf : Free φ.toLinearMap B) (hs : ∀ i : ℕ, S i ∈ B (some i))
    (hx : ∀ i, X i ∈ B none) (hxs : ∀ i, IsSelfAdjoint (X i))
    (hsall : ∀ j, IsSelfAdjoint (S j))
    (T : Fin n → coarse φ X m) :
    ∃ e : coarse φ X m ≃ₗᵢ[ℂ] firstSpace φ X (fun j : Fin m => S j),
      (∀ p, (e (basic φ X p) : φ.GNS) = noise φ X (fun j : Fin m => S j) p) ∧
      ∀ (Y : ℝ → Fin n → A), 0 ≤ C →
        quadratic φ X Y (fun i => realize e (T i)) C →
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ w, φ (word (Y ε) w) = φ (word X w)) →
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j, Y ε j ∈ GeneratedCore.generated φ X S) →
        CoarseRank.dimension T ≤ MicrostateProfile.dimension φ.toLinearMap X R := by
  obtain ⟨e,he⟩ := CoarseIsometry.isometry φ X (fun j : Fin m => S j) hτ htr
    (WickPacking.restrict_free φ hf m) hx (fun i => hs i) (fun i => WickChain.centered (hw i))
    (fun i => WickChain.variance (hw i) hτ) (fun i => hsall i)
  refine ⟨e,he,?_⟩
  intro Y hC hy hlaw hgen
  rw [CoarseRank.value htr e he T hxs]
  refine WickPacking.bound φ hτ hfaith hR hcut hne hw htr B hf hs hx hxs hsall
    _ ?_ Y hC hy hlaw hgen
  intro i
  exact (full φ X (fun j : Fin m => S j) htr hxs).le (e (T i)).property

theorem rank_bound
    (hτ : φ 1 = 1) (hfaith : Function.Injective (embed φ))
    (hR : 16 ≤ R) (hcut : ∀ j, ‖X j‖ < R) (hne : Approximable φ.toLinearMap X R)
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
        CoarseSupport.rank U ≤ MicrostateProfile.dimension φ.toLinearMap X R := by
  rw [CoarseSupport.rank_eq U hu]
  exact bound φ hτ hfaith hR hcut hne hw htr B hf hs hx hxs hsall (CoarseSupport.rows U)

end Microstates.CoarsePacking
