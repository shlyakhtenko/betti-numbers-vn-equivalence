import Microstates.DriverShift

namespace Microstates.ShiftProduct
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




variable (hc : ∀ j, IsRegularCocycle (c j)) (g h : G)
theorem limit_map {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) (f : A ≃⋆ₐ[ℂ] A)
    (tr : ∀ a, τ.positiveMap (f a) = τ.positiveMap a)
    (x y : ℕ → A) (a b : A)
    (hx : Tendsto (fun n => traceHilbertInclusion (faithfulTraceOfState τ) (x n)) atTop
      (𝓝 (traceHilbertInclusion (faithfulTraceOfState τ) a)))
    (hy : Tendsto (fun n => traceHilbertInclusion (faithfulTraceOfState τ) (y n)) atTop
      (𝓝 (traceHilbertInclusion (faithfulTraceOfState τ) b)))
    (he : ∀ n, f (x n) = y n) : f a = b := by
  apply traceHilbertInclusion_injective (faithfulTraceOfState τ)
  refine tendsto_nhds_unique ?_ hy
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply (tendsto_iff_norm_sub_tendsto_zero.mp hx).congr'
  refine Eventually.of_forall fun n => ?_
  dsimp only
  rw [← map_sub,← map_sub,← he,← map_sub]
  exact (traceHilbertInclusion_norm_of_traceHom τ τ (f : A →⋆ₐ[ℂ] A) tr _).symm

include hc


theorem shift {t : ℝ} (ht : 0 < t) :
    act G g (U c t h) = (V G (weight c (g*h) - weight c g) t).val := by
  exact limit_map (state (H G)) (act G g) (BrownianOrbit.trace G g)
    (fun n => run (path G (weight c h)) t n)
    (fun n => run (path G (weight c (g*h) - weight c g)) t n) _ _
    (DyadicLimit.limit G (weight c h) ht)
    (DyadicLimit.limit G (weight c (g*h) - weight c g) ht)
    (DriverShift.grid c hc g h ht)

theorem reduce {t : ℝ} (ht : 0 < t) {y : Alg (H G)}
    (hy : Maps (RotationMap.rotate (fixed c g) t)
      (V G (weight c (g*h) - weight c g) t).val y) :
    Maps (alpha c g t) (U c t h) y := by
  let a : AdaptedLimit.past G m t := ⟨U c t h,CocyclePath.adapted c t h⟩
  refine ⟨a,rfl,?_⟩
  have hx : Maps (RotationMap.rotate (fixed c g) t)
      (V G (weight c (g*h) - weight c g) t).val (alpha c g t a) :=
    ⟨ShiftPast.move m g t a,shift c hc g h ht,rfl⟩
  exact hx.unique hy

end
end Microstates.ShiftProduct
