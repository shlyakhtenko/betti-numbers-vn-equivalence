import Microstates.SemicircularPacking
import Microstates.WickRule

namespace Microstates.WickPacking
open scoped ComplexOrder GaussianPacking
open TracialAction RowOrbit JointLift QuadraticVariation FreeConjugation PackingReduction
open MeasureTheory ProbabilityTheory Filter Topology MatrixTuple MicrostateProfile UniformLift

variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : A →ₚ[ℂ] ℂ) {n m : ℕ} {X : Fin n → A} {S : ℕ → A} {R C : ℝ}

omit [StarOrderedRing A] in
theorem restrict_free {D : Option ℕ → StarSubalgebra ℂ A}
    (hf : Free φ.toLinearMap D) (l : ℕ) :
    Free φ.toLinearMap (fun i : Option (Fin l) => D (i.map Fin.val)) := by
  intro i x h
  apply hf (i := i.map Fin.val)
  induction h with
  | single h t => exact .single h t
  | @cons i j a b h t ne _ ih =>
    refine .cons h t ?_ ih
    cases i <;> cases j <;> simp_all [Fin.ext_iff]

theorem bound
    (hτ : φ 1 = 1) (hfaith : Function.Injective (embed φ))
    (hR : 16 ≤ R) (hcut : ∀ j, ‖X j‖ < R) (hne : Approximable φ.toLinearMap X R)
    (hw : ∀ j, WickChain.Standard φ.toLinearMap (S j))
    (htr : ∀ a b, φ (a*b) = φ (b*a))
    (B : Option ℕ → StarSubalgebra ℂ A)
    (hf : Free φ.toLinearMap B) (hs : ∀ i : ℕ, S i ∈ B (some i))
    (hx : ∀ i, X i ∈ B none) (hxs : ∀ i, IsSelfAdjoint (X i))
    (hsall : ∀ j, IsSelfAdjoint (S j))
    (V : Fin n → φ.GNS)
    (hV : ∀ i, V i ∈ bimodule φ htr X (fun j : Fin m => embed φ (S j)))
    (Y : ℝ → Fin n → A) (hC : 0 ≤ C) (hy : quadratic φ X Y V C)
    (hlaw : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ w, φ (word (Y ε) w) = φ (word X w))
    (hgen : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j, Y ε j ∈ GeneratedCore.generated φ X S) :
    (∑ i : Fin m, ‖(bimodule φ htr X V).starProjection (embed φ (S i))‖^2) ≤
      MicrostateProfile.dimension φ.toLinearMap X R := by
  exact SemicircularPacking.bound φ hτ hfaith hR hcut hne (WickRule.rule hτ hf hx hs hw)
    htr (fun i : Option (Fin m) => B (i.map Fin.val)) (restrict_free φ hf m)
    (fun i => hs i) (fun i => WickChain.centered (hw i))
    (fun i => WickChain.variance (hw i) hτ) hx hxs hsall V hV Y hC hy hlaw hgen

end Microstates.WickPacking
