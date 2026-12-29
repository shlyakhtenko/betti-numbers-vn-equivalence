import Microstates.GroupDimension

namespace Microstates.CanonicalLower
open DimensionLower GroupDimension
open Complementation FreeComplements TracialAction MatrixTrace DiagonalNoise VelocityPair
open QuadraticVariation FreeConjugation Filter Topology MicrostateProfile CartesianTuple
open Laplacian CocycleEstimate
open scoped ComplexOrder Microstates.ProductOrder
noncomputable section
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1400000
variable {A G : Type} [Group G] [DecidableEq G] [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (φ : A →ₚ[ℂ] ℂ) {m : ℕ} (u : G →* A)
    (q : FreeGroup (Fin m) →* G) (S : ℕ → A) (ht : ∀ a b, φ (a*b) = φ (b*a))

theorem lower [Infinite G] [Group.FG G]
    (hq : Function.Surjective q) (rels : Finset (FreeGroup (Fin m)))
    (pres : q.ker = Subgroup.normalClosure (rels : Set _))
    (F : Finset G) (hF : Set.range (generatorsOf q) = (F : Set G))
    (hτ : φ 1 = 1) (hfaith : Function.Injective (embed φ))
    (hne : Admissible q)
    (hw : ∀ j, WickChain.Standard φ.toLinearMap (S j))
    (B : Option ℕ → StarSubalgebra ℂ A)
    (hf : Free φ.toLinearMap B) (hs : ∀ i : ℕ, S i ∈ B (some i))
    (hsall : ∀ j, IsSelfAdjoint (S j))
    (hu : ∀ g, u g ∈ B none) (inv : ∀ g, star (u g) = u g⁻¹)
    (reg : ∀ g, φ (u g) = if g = 1 then 1 else 0)
    (flow : Integration φ u q S ht F) :
    1 + Betti.betaOne G ≤ value q hne := by
  have k := transfer q φ u hτ ht hfaith inv reg hne
  rw [same q φ u hτ ht hfaith inv reg hne k]
  exact DimensionLower.lower φ u q S ht hq rels pres F hF hτ hfaith k hw B hf hs hsall hu inv reg flow

omit [DecidableEq G] in
theorem vanishing [Group.FG G] (hq : Function.Surjective q) (h : Admissible q)
    (lo : 1 + Betti.betaOne G ≤ value q h) (hi : value q h ≤ 1) : Betti.betaOne G = 0 := by
  refine le_antisymm (by linarith) ?_
  rw [Betti.betaOne_eq q hq, Dimension.firstBetti]
  letI := Dimension.harmonic_hasProjection q
  exact MatrixTrace.tr_nonneg isStarProjection_starProjection.nonneg

end
end Microstates.CanonicalLower
