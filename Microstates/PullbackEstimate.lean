import Microstates.GlobalAction
import Microstates.InfiniteError

namespace Microstates.PullbackEstimate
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

open CocycleRates
open scoped Microstates.ProductOrder
set_option synthInstance.maxHeartbeats 120000
local notation "J" => traceHilbertInclusion (faithfulTraceOfState (state (H G)))

theorem kernel (G : Type) [Group G] (m : ℕ) (t : ℝ) :
    AdaptedLimit.past G m t ≤ NoiseKernel.K G := by
  have h : TimePast.raw (coord G (m := m)) t ≤ NoiseKernel.K G := by
    apply StarAlgebra.adjoin_le
    rintro _ ⟨s,hs,he,i,rfl⟩
    exact KernelAction.stable G i.1 (BrownianNoise.inside G _)
  intro x hx
  apply WickJoint.twice (state (H G)) (NoiseKernel.partK G)
  intro ε he
  obtain ⟨a,ha,e⟩ := hx ε he
  exact ⟨a,h ha,e⟩

theorem driver (hr : ∀ j g h, (c j g h).im = 0) (g : G) {t : ℝ} (ht : 0 ≤ t) :
    Maps (RotationMap.rotate c t) (path G (weight c g) t) (RotationSeries.driver c g t) := by
  refine TraceGraphLimit.normLimit (RotationMap.trace c t) ?_
    (AdaptedLimit.driver G _ ht le_rfl) (RotationSeries.original_limit c hr g ht)
    (RotationSeries.rotated_limit c hr g ht)
  intro E
  exact TraceGraphLimit.sum E (fun h _ => TraceGraphLimit.sum Finset.univ
    (fun j _ => (RotationMap.moves c ht le_rfl (h,j)).smul (c j g h)))

theorem norm_eq {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (τ : FaithfulTracialState A) {S : StarSubalgebra ℂ A} {f : S →⋆ₐ[ℂ] A}
    (tr : ∀ z, τ.positiveMap (f z) = τ.positiveMap z.val)
    {x y : A} (h : Maps f x y) :
    ‖traceHilbertInclusion (faithfulTraceOfState τ) x‖ =
      ‖traceHilbertInclusion (faithfulTraceOfState τ) y‖ := by
  have e := h.distance (TraceGraph.zero _) tr
  rw [map_zero,dist_zero_right,dist_zero_right] at e
  exact e.symm

theorem estimate (hr : ∀ j g h, (c j g h).im = 0) (hc : ∀ j, IsRegularCocycle (c j))
    {F : Finset G} {K t : ℝ} (hK : 0 ≤ K)
    (ho : Laplacian.weighted (fun h => ∑ a ∈ F, row c a h) ≤ K • Laplacian.generators F)
    {g : G} (hg : g ∈ F) (ht : 0 < t) {x : Alg (H G)}
    (h : Maps (RotationMap.rotate c t) x (U c t g)) :
    ‖J (x - 1 - Complex.I • path G (weight c g) t)‖ ≤
      (DyadicVariation.constant G (weight c g) +
        Real.sqrt (K * ∑ a ∈ F, ‖vec c a‖^2)) * t := by
  have he := norm_eq (state (H G)) (RotationMap.trace c t)
    ((h.sub (TraceGraph.one _)).sub ((driver c hr g ht.le).smul Complex.I))
  exact he.trans_le (InfiniteError.variation c hr hc hK ho hg ht)

end
end Microstates.PullbackEstimate
