import Microstates.RotationTests

namespace Microstates.ActionMultiplication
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
local notation "J" => traceHilbertInclusion (faithfulTraceOfState (state (H G)))






variable (g h : G) {t : ℝ}

theorem rotated (ht : 0 < t) (z : Space (G × Fin m)) :
    Maps (RotationMap.rotate (fixed c g) t) (V G (z-weight c g) t).val
      (star (U c t g) * (V G z t).val) :=
  PairIdentification.identify (D := layers G m t) (u := twists G (weight c g) ht)
    (τ := state (H G)) (a := fun n => (approx G (z-weight c g) ht n).val)
    (b := fun n => ProductFusion.left (ProductFusion.turned
      (inc (path G (weight c g)) t n) (inc (path G (z-weight c g)) t n)) (2^n))
    (RotationMap.trace (fixed c g) t) (fun n => PrefixPair.trace G (weight c g) ht n)
    (fun n => product_pair G (weight c g) ht (z-weight c g) n (2^n))
    (DyadicLimit.limit G (z-weight c g) ht) (FusionLimit.rotated G (weight c g) ht z).limit
    (AdaptedLimit.adapted G (z-weight c g) t) (RotationTests.dense c g ht (z-weight c g))

theorem image (hc : ∀ j, IsRegularCocycle (c j)) (ht : 0 ≤ t) :
    Maps (alpha c g t) (U c t h) (star (U c t g) * U c t (g*h)) := by
  rcases ht.eq_or_lt with rfl|hp
  · simp only [CocyclePath.zero,star_one,mul_one]
    exact TraceGraph.one _
  exact ShiftProduct.reduce c hc g h hp (rotated c g hp (weight c (g*h)))

theorem multiplication (hc : ∀ j, IsRegularCocycle (c j)) (ht : 0 ≤ t) :
    U c t (g*h) = U c t g * alpha c g t ⟨U c t h,CocyclePath.adapted c t h⟩ := by
  have hx : Maps (alpha c g t) (U c t h)
      (alpha c g t ⟨U c t h,CocyclePath.adapted c t h⟩) :=
    ⟨⟨U c t h,CocyclePath.adapted c t h⟩,rfl,rfl⟩
  rw [hx.unique (image c g h hc ht),← mul_assoc,(CocyclePath.unit c t g).2,one_mul]

end
end Microstates.ActionMultiplication
