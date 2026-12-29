import Microstates.FlowRate
import Microstates.ScaledVariation

namespace Microstates.FlowBound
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

open CocycleScale

theorem coefficient (ε K : ℝ) (g : G) (F : Finset G) :
    (DyadicVariation.constant G (weight (scale c ε) g) +
      Real.sqrt (ε^2 * K * ∑ a ∈ F, ‖vec (scale c ε) a‖^2)) * 1 =
    (DyadicVariation.constant G (weight c g) + Real.sqrt (K * ∑ a ∈ F, ‖vec c a‖^2)) * ε^2 := by
  rw [ScaledVariation.quadratic,FlowRate.radical,mul_one,add_mul]

set_option maxHeartbeats 5100000 in
theorem uniform {F : Finset G} {K : ℝ}
    (hgen : Subgroup.closure (F : Set G) = ⊤) (hF : ∀ g ∈ F, g⁻¹ ∈ F)
    (hc : ∀ j, IsRegularCocycle (c j)) (hr : ∀ j g h, (c j g h).im = 0) (hK : 0 ≤ K)
    (ho : Laplacian.weighted (fun h => ∑ a ∈ F, row c a h) ≤ K • Laplacian.generators F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, ∃ P : G → Alg (H G),
      Twist.Law (image G) P ∧ (∀ g, P g ∈ NoiseKernel.K G) ∧
      ∀ g ∈ F, ‖J (P g - 1 - Complex.I • (ε • path G (weight c g) 1))‖ ≤ C * ε^2 := by
  let D := fun g => DyadicVariation.constant G (weight c g) + Real.sqrt (K * ∑ a ∈ F, ‖vec c a‖^2)
  refine ⟨∑ g ∈ F, |D g|,Finset.sum_nonneg (fun g _ => abs_nonneg _),?_⟩
  intro ε
  obtain ⟨P,hp,hk,he⟩ := FixedVariation.exists_twist (scale c ε) hgen hF
    (CocycleScale.regular c ε hc) (CocycleScale.real c ε hr)
    (mul_nonneg (sq_nonneg ε) hK) (FlowRate.rescale c ho ε) zero_lt_one
  refine ⟨P,hp,hk,fun g hg => ?_⟩
  rw [← ScaledVariation.linear c ε g]
  have h := (he g hg).trans_eq (coefficient c ε K g F)
  exact h.trans (mul_le_mul_of_nonneg_right ((le_abs_self (D g)).trans
    (Finset.single_le_sum (f := fun a => |D a|) (fun a _ => abs_nonneg _) hg)) (sq_nonneg ε))

end
end Microstates.FlowBound
