import Microstates.NoiseMotion

/-! A concrete setting for the missing deformation in the dimension bound. -/
namespace Microstates.NoiseLower
open CStarAbsorption CanonicalTrace Complementation StageIdentification NoiseHost
  DimensionLower GroupDimension NoiseMotion
open scoped ComplexOrder
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)
variable (G : Type) [Group G]

def noise := (NoiseGenerators.family G).choose

theorem standard (i : ℕ) : WickChain.Standard (state (H G)).positiveMap.toLinearMap
    (noise G i) := (NoiseGenerators.family G).choose_spec.2.1 i

theorem symmetric (i : ℕ) : IsSelfAdjoint (noise G i) :=
  (NoiseGenerators.family G).choose_spec.1 i

theorem mem (i : ℕ) : noise G i ∈ pieces G (some i) :=
  (NoiseGenerators.family G).choose_spec.2.2.1 i

variable {G} [DecidableEq G] {m : ℕ} (q : FreeGroup (Fin m) →* G)

def Deformation (F : Finset G) :=
  Motion (state (H G)).positiveMap (image G) q (noise G) (state (H G)).tracial F

theorem lower [Infinite G] [Group.FG G]
    (hq : Function.Surjective q) (rels : Finset (FreeGroup (Fin m)))
    (pres : q.ker = Subgroup.normalClosure (rels : Set _))
    (F : Finset G) (hF : Set.range (generatorsOf q) = (F : Set G))
    (hne : Admissible q) (flow : Deformation q F) :
    1 + Betti.betaOne G ≤ value q hne := by
  refine CanonicalLower.lower (state (H G)).positiveMap (image G) q (noise G)
    (state (H G)).tracial hq rels pres F hF (state (H G)).normalized
    (GroupDimension.faithful (state (H G))) hne (standard G) (pieces G)
    (NoiseHost.independent G) (mem G) (symmetric G) (NoiseGenerators.base_mem G)
    (NoiseHost.inv G) (NoiseHost.reg G) ?_
  exact integration (state (H G)).positiveMap (image G) q (noise G) (state (H G)).tracial
    hq (NoiseHost.inv G) (symmetric G) (state (H G)).normalized (state (H G)).faithful
    (NoiseGenerators.family G).choose_spec.2.2.2 F flow

end
end Microstates.NoiseLower
