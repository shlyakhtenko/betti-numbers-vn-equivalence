import Microstates.VelocityRank
import Microstates.JungPacking

/-! The packing step in Theorem C, with the quadratic perturbation as input. -/
namespace Microstates.GroupPacking
open Complementation TracialAction MatrixTrace DiagonalNoise VelocityPair
open QuadraticVariation FreeConjugation Filter Topology MicrostateProfile
open scoped ComplexOrder
variable {A G : Type} [Group G] [DecidableEq G] [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (φ : A →ₚ[ℂ] ℂ) {m : ℕ} {X : Fin (m+m) → A}
    {S : ℕ → A}

local notation "W" => PiLp 2 (fun _ : Fin m => GroupHilbert G)

set_option maxHeartbeats 900000 in
theorem lower
    (hτ : φ 1 = 1) (hfaith : Function.Injective (embed φ))
    (hne : Approximable φ.toLinearMap X (Jung.cutoff X))
    (hw : ∀ j, WickChain.Standard φ.toLinearMap (S j))
    (ht : ∀ a b, φ (a*b) = φ (b*a))
    (B : Option ℕ → StarSubalgebra ℂ A)
    (hf : Free φ.toLinearMap B) (hs : ∀ i : ℕ, S i ∈ B (some i))
    (hx : ∀ i, X i ∈ B none) (hxs : ∀ i, IsSelfAdjoint (X i))
    (hsall : ∀ j, IsSelfAdjoint (S j))
    (u : G →* A) (hu : ∀ g, u g ∈ B none) (inv : ∀ g, star (u g) = u g⁻¹)
    (reg : ∀ g, φ (u g) = if g = 1 then 1 else 0)
    (gen : ∀ g, u g ∈ Algebra.adjoin ℂ (Set.range X))
    (s : Fin m → G) (M : W →L[ℂ] W) (hm : InAlgebra M) (ha : 0 ≤ M) :
    ∃ L : W →ₗᵢ[ℂ] φ.GNS, (∀ i, L (basic i) = orbit φ u (fun j : Fin m => S j) i) ∧
      ∀ (C : ℝ) (Y : ℝ → Fin (m+m) → A), 0 ≤ C →
        quadratic φ X Y (velocity φ ht u s (fun i => L (M (basic (i,1))))) C →
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ w, φ (word (Y ε) w) = φ (word X w)) →
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j, Y ε j ∈ GeneratedCore.generated φ X S) →
        Rank.rank M ≤ Jung.deltaZero φ.toLinearMap X hne := by
  obtain ⟨L,hL⟩ := diagonal φ u (fun j : Fin m => S j) hτ ht (WickPacking.restrict_free φ hf m)
    (fun j => hs j) (fun j => WickChain.centered (hw j))
    (fun j => WickChain.variance (hw j) hτ) (fun j => hsall j) hu inv reg
  refine ⟨L,hL,?_⟩
  intro C Y hc hy law generated
  obtain ⟨mem,bound⟩ := VelocityRank.comparison φ ht u (fun j : Fin m => S j) L hL X hxs gen s M hm ha
  rw [Jung.deltaZero_eq]
  exact bound.trans (WickPacking.bound φ hτ hfaith (Jung.cutoff_ge X) (Jung.cutoff_lt X)
    hne hw ht B hf hs hx hxs hsall _ mem Y hc hy law generated)

end Microstates.GroupPacking
