import Microstates.MildMotion
import Microstates.CutSelection

namespace Microstates.MildIdentity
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

open MildWeights MildDamping FiniteChange
local notation "J" => traceHilbertInclusion (faithfulTraceOfState (state (H G)))
open CocycleRates Laplacian
open scoped Microstates.ProductOrder
set_option synthInstance.maxHeartbeats 120000

omit [Group G] in
theorem magnitude (hr : ∀ j g h, (c j g h).im = 0) (g : G) (t s : ℝ) (i : G × Fin m) :
    ‖z (weight c g) t s i‖^2 = Real.exp (-(t-s)*‖vec c g‖^2) * StochasticRecovery.weight c g i := by
  have e : ‖weight c g‖ = ‖vec c g‖ := CocycleWeights.norm _ (fun j h => hr j g h)
  rw [MildWeights.norm,e]
  have h : ((weight c g i : ℝ) : ℂ) = c i.2 g i.1 := Complex.ext rfl (by simp [hr])
  rw [StochasticRecovery.weight,← h,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem mild [Countable G] (hr : ∀ j g h, (c j g h).im = 0) (g : G) :
    BrownianRecovery.Mild (state (H G)).positiveMap.toLinearMap (motion c) (U c) c g := by
  intro t ht
  rcases ht.eq_or_lt with rfl|ht
  · obtain ⟨F,hF⟩ := exists_seq_tendsto (atTop : Filter (Finset (G × Fin m)))
    refine ⟨F,fun _ _ => 0,fun _ => 0,z (weight c g) 0,1,hF,
      fun _ => ⟨rfl,rfl,monotone_const⟩,?_,fun s _ => magnitude c hr g 0 s,?_⟩
    · exact fun _ _ => Eventually.of_forall fun _ _ h => False.elim (Nat.not_lt_zero _ h)
    · simp [StepIsometry.integral,CocyclePath.zero,TraceDistance.square]
  obtain ⟨F,n,hF,hn,h⟩ := MildMotion.approximation c g ht
  exact ⟨F,fun k => mesh t (n k),fun k => 2^(n k),z (weight c g) t,
    decay (t*(‖weight c g‖^2/2)),hF,fun k => MeshSample.partition ht (n k),
    MildDiagonal.meshZero t hn,fun s _ => magnitude c hr g t s,h⟩

variable {F : Finset G} {K : ℝ}
    (hgen : Subgroup.closure (F : Set G) = ⊤) (hF : ∀ g ∈ F, g⁻¹ ∈ F)
    (hc : ∀ j, IsRegularCocycle (c j)) (hr : ∀ j g h, (c j g h).im = 0) (hK : 0 ≤ K)
    (ho : weighted (fun h => ∑ g ∈ F, row c g h) ≤ K • generators F)

include hgen hF hc hr hK ho

theorem membership {t : ℝ} (ht : 0 ≤ t) (g : G) : U c t g ∈ B c t := by
  letI : Countable G := CutSelection.countable hgen
  exact MildRecovery.membership c hgen hF hc hK ho (fun i _ => mild c hr i) ht g

theorem filtration (t : ℝ) : B c t = AdaptedLimit.past G m t :=
  (RotationRecovery.equal c (fun _ hs _ => membership c hgen hF hc hr hK ho hs)).symm

end
end Microstates.MildIdentity
