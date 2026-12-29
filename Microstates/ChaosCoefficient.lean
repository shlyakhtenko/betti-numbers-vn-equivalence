import Microstates.ChaosTruncate
import Microstates.ChaosInvariant
import Microstates.RotatedChaos
import Microstates.MildRecovery


namespace Microstates.ChaosCoefficient
open GlobalAction
open AllTimes
open FiltrationAction ActionLaw
open RotationChain
open PrefixPair PairTest
open ActionCandidate DyadicLimit
open FreeComplements CocycleWeights BrownianOrbit
open RotationRecovery TraceGraph
open RotationMoments
open JointRotation CommonRefinement RotatedGrid RotatedLimit CocyclePath
open DyadicUnitary Filter
open scoped Topology
open DyadicMesh NormedSpace DriverPath ProductGrid
open CStarAbsorption CanonicalTrace Complementation StageIdentification NoiseHost
  NoiseLower TimeIncrements TimeVectors FieldSeries FreeConjugation
open scoped ComplexOrder
noncomputable section
attribute [-instance] groupOperatorStarOrderedRing groupOperatorSpectralOrder
set_option maxHeartbeats 1600000
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)
variable {G : Type} [Group G] {m : ℕ} (c : Fin m → G → GroupHilbert G)

open Laplacian CocycleRates
open scoped Microstates.ProductOrder
set_option synthInstance.maxHeartbeats 120000


open ChaosParseval TraceDistance SplitCounts SplitDistribution FirstSplit
local notation "J" => traceHilbertInclusion (faithfulTraceOfState (state (H G)))

open ChaosWord

def value (n : ℕ) (g : G) (t : ℝ) := energy J (layer (motion c) t n) (J (U c t g))

theorem norm_one (g : G) (t : ℝ) : ‖J (U c t g)‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← RotationCauchy.sq, square_unitary (state (H G)).normalized (CocyclePath.unit c t g), one_pow]

theorem right (hc : ∀ j, IsRegularCocycle (c j)) (n : ℕ) (g h : G) {t : ℝ} (ht : 0 ≤ t) :
    energy J (layer (motion c) t n) (J (star (U c t h) * U c t g)) =
      value c n (h⁻¹ * g) t :=
  ChaosInvariant.quotient (state (H G)) (S := motion c) (rotatedMotion c)
    (fun _ _ => rfl) (AllTimes.action c hc h) (GlobalAction.trace c hc h)
    (pathUnit c t) g h (GlobalAction.unit c t h) (GlobalAction.cocycle c hc ht h)
    (Equiv.prodCongr (Equiv.mulLeft h) (Equiv.refl (Fin m)))
    (fun _ hs i => GlobalAction.shifted c hc h hs i) t n (norm_one c (h⁻¹*g) t)

theorem bounded (n : ℕ) (g : G) (t : ℝ) : value c n g t ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨sq_nonneg _,?_⟩
  have e := ChaosDefect.difference J (layer (motion c) t n) _ (norm_one c g t)
  exact sub_nonneg.mp (e ▸ sq_nonneg _)

theorem continuous (n : ℕ) (g : G) (t : ℝ) :
    ContinuousOn (value c n g) (Set.Icc 0 t) := by
  classical
  have h := (proj J (layer (motion c) t n)).continuous.comp_continuousOn
    ((CocyclePath.continuous c g).mono (show Set.Icc 0 t ⊆ Set.Ici 0 from Set.Icc_subset_Ici_self))
  refine (h.norm.pow 2).congr ?_
  intro s hs
  exact (congrArg (fun z => ‖z‖ ^ 2)
    (ChaosTruncate.stable (RotationCauchy.faithful (state (H G)))
      (IncrementLaw.increments (RotationCauchy.faithful _) (RotatedLaw.law c))
      J (ChaosPast.inner_eq _) hs.1 hs.2 (CocyclePath.adapted c s g) n)).symm

end
end Microstates.ChaosCoefficient
