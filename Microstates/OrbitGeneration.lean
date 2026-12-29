import Microstates.IdentityNoise

namespace Microstates.OrbitGeneration
open IdentityNoise
open CStarAbsorption CanonicalTrace Complementation StageIdentification NoiseHost
  NoiseLower TimeIncrements TimeVectors FieldSeries FreeConjugation DriverPath
  BlockPast BoundedClosure
open scoped ComplexOrder
noncomputable section
set_option maxHeartbeats 2000000
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)
variable (G : Type) [Group G]
local notation "τ" => (state (H G))

def join (m : ℕ) (t : ℝ) :=
  algebra τ (groupPart G ⊔ start G m t)

theorem group (m : ℕ) (t : ℝ) : groupPart G ≤ join G m t :=
  fun _ hx => inc τ (groupPart G ⊔ start G m t) ((show groupPart G ≤ groupPart G ⊔ start G m t from le_sup_left) hx)

theorem unit (m : ℕ) (t : ℝ) (g : G) : image G g ∈ join G m t :=
  group G m t (inc τ _ (StarAlgebra.subset_adjoin ℂ (Set.range (image G)) ⟨g,rfl⟩))

theorem base (m : ℕ) (t : ℝ) : start G m t ≤ join G m t :=
  fun _ hx => inc τ (groupPart G ⊔ start G m t) ((show start G m t ≤ groupPart G ⊔ start G m t from le_sup_right) hx)

theorem past (m : ℕ) (t : ℝ) : AdaptedLimit.past G m t ≤ join G m t := by
  apply IdentityBlocks.extend
  apply StarAlgebra.adjoin_le
  rintro _ ⟨s,hs,ht,⟨g,j⟩,rfl⟩
  change coord G s (g,j) ∈ join G m t
  rw [coord,BrownianOrbit.formula]
  exact mul_mem (mul_mem (unit G m t g)
    (base G m t (TimePast.mem τ (fun r (i : Fin m) => BrownianNoise.motion G i r) hs ht j)))
    (unit G m t g⁻¹)

theorem generated (m : ℕ) (t : ℝ) :
    algebra τ (groupPart G ⊔ AdaptedLimit.past G m t) = join G m t := by
  apply le_antisymm
  · exact IdentityBlocks.extend τ (sup_le (group G m t) (past G m t))
  · apply IdentityBlocks.extend τ
    exact fun _ hx => inc τ _ (sup_le_sup_left (IdentityNoise.sub G m t) (groupPart G) hx)

end
end Microstates.OrbitGeneration
