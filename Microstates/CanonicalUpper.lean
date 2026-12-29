import Microstates.NoiseExtraction
import Microstates.GroupDimension

namespace Microstates.CanonicalUpper
open DimensionLower GroupDimension TracialAction FreeConjugation Filter MicrostateProfile
open EntropyFromFisher JacobianScore GroupLetters NoiseExtraction
open scoped ComplexOrder Topology
noncomputable section
variable {A G : Type} [Group G] [DecidableEq G] [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (φ : A →ₚ[ℂ] ℂ) {m : ℕ} (u : G →* A)
    (q : FreeGroup (Fin m) →* G) (S : ℕ → A) (ht : ∀ a b, φ (a*b) = φ (b*a))

open Complementation CStarAbsorption
local instance (D : Type) [Group D] :
    IsClosed ((groupVonNeumannAlgebra D).toStarSubalgebra : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing ((groupVonNeumannAlgebra D).toStarSubalgebra) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)

def Uniform [Group.FG G] (q : FreeGroup (Fin m) →* G) : Prop :=
  ∃ B : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ),
    Jung.packing (CanonicalTrace.state G).positiveMap.toLinearMap (X (GroupDimension.left G) q) a ≤
      (1 + Betti.betaOne G) * |Real.log a| + B

set_option maxHeartbeats 1500000 in
include ht in
theorem upper [Infinite G] [Group.FG G]
    (hq : Function.Surjective q) (hf : FiniteTest.HasFiniteTest q)
    (hτ : φ 1 = 1) (hfaith : Function.Injective (embed φ)) (hne : Admissible q)
    (hw : ∀ j, WickChain.Standard φ.toLinearMap (S j))
    (B : Option ℕ → StarSubalgebra ℂ A)
    (hfree : Free φ.toLinearMap B) (hs : ∀ i : ℕ, S i ∈ B (some i))
    (hsall : ∀ j, IsSelfAdjoint (S j)) (hu : ∀ g, u g ∈ B none)
    (inv : ∀ g, star (u g) = u g⁻¹) (reg : ∀ g, φ (u g) = if g = 1 then 1 else 0)
    (hc : ∃ C, Comparison φ.toLinearMap (X u q) (score φ (X u q) (fun i => S i)) C) :
    value q hne ≤ 1 + Betti.betaOne G ∧ (FoxSpectral.LogIntegrable G → Uniform q) := by
  obtain ⟨C,hc⟩ := hc
  let T := fun j : Fin (m+m) => S j
  obtain ⟨L,hL⟩ := SignedFrame.isometry φ ht q u T hτ (WickPacking.restrict_free φ hfree (m+m))
    (fun j => hs j) (fun j => WickChain.centered (hw j))
    (fun j => WickChain.variance (hw j) hτ) (fun j => hsall j) hu inv reg
  have he := equivariant φ ht q u T L hL inv
  have hx := extract φ ht q u T L hL
  have hn := FrameAdjoint.energy L
  constructor
  · have hk := transfer q φ u hτ ht hfaith inv reg hne
    rw [same q φ u hτ ht hfaith inv reg hne hk]
    exact FoxEntropy.dimension φ ht q u inv hq hf T _ he hn hx hc hk
  · intro hd
    have h := FoxEntropy.bounded φ ht q u inv hq hf T _ he hn hx hc hd
    change ∃ B : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ),
      Jung.packing φ.toLinearMap (X u q) a ≤ (1 + Betti.betaOne G) * |Real.log a| + B at h
    unfold Uniform Jung.packing Jung.count
    unfold Jung.packing Jung.count at h
    simp only [← spaces q φ u hτ ht hfaith inv reg] at h
    exact h

end
end Microstates.CanonicalUpper
