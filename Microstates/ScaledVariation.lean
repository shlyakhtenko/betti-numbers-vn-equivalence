import Microstates.FixedVariation
import Microstates.CocycleScale

namespace Microstates.ScaledVariation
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

theorem linear (ε : ℝ) (g : G) :
    path G (weight (scale c ε) g) 1 = ε • path G (weight c g) 1 := by
  rw [weights]
  apply (DriverPath.total G _ 1 zero_le_one).unique
  simpa only [lp.coeFn_smul, Pi.smul_apply,smul_assoc] using
    (DriverPath.total G (weight c g) 1 zero_le_one).const_smul ε

theorem quadratic (ε : ℝ) (g : G) :
    DyadicVariation.constant G (weight (scale c ε) g) =
    DyadicVariation.constant G (weight c g) * ε^2 := by
  rw [weights,DyadicVariation.constant,DyadicVariation.constant,norm_smul,Real.norm_eq_abs]
  simp only [mul_pow,sq_abs]
  ring

omit [Group G] in
theorem radical (ε : ℝ) (F : Finset G) :
    Real.sqrt (ε^2 * ∑ a ∈ F, ‖vec (scale c ε) a‖^2) =
      Real.sqrt (∑ a ∈ F, ‖vec c a‖^2) * ε^2 := by
  simp_rw [vectors,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [← Finset.mul_sum,← mul_assoc,← sq,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (sq_nonneg _),mul_comm]

theorem coefficient (ε : ℝ) (g : G) (F : Finset G) :
    (DyadicVariation.constant G (weight (scale c ε) g) +
      Real.sqrt (ε^2 * ∑ a ∈ F, ‖vec (scale c ε) a‖^2)) * 1 =
    (DyadicVariation.constant G (weight c g) + Real.sqrt (∑ a ∈ F, ‖vec c a‖^2)) * ε^2 := by
  rw [quadratic,radical,mul_one,add_mul]

set_option maxHeartbeats 4200000 in
theorem uniform (q : FreeGroup (Fin m) →* G) {F : Finset G}
    (hgen : Subgroup.closure (F : Set G) = ⊤) (hF : ∀ g ∈ F, g⁻¹ ∈ F)
    (hq : Set.range (fun i => q (FreeGroup.of i)) = (F : Set G))
    (hc : ∀ j, IsRegularCocycle (c j)) (hr : ∀ j g h, (c j g h).im = 0)
    (ho : Laplacian.weighted (CocycleEstimate.cocycleMass q c) ≤ Laplacian.generators F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, ∃ P : G → Alg (H G),
      Twist.Law (image G) P ∧ (∀ g, P g ∈ NoiseKernel.K G) ∧
      ∀ g ∈ F, ‖J (P g - 1 - Complex.I • (ε • path G (weight c g) 1))‖ ≤ C * ε^2 := by
  let D := fun g => DyadicVariation.constant G (weight c g) + Real.sqrt (∑ a ∈ F, ‖vec c a‖^2)
  refine ⟨∑ g ∈ F, |D g|,Finset.sum_nonneg (fun g _ => abs_nonneg _),?_⟩
  intro ε
  obtain ⟨P,hp,hk,he⟩ := FixedVariation.exists_twist (scale c ε) hgen hF
    (regular c ε hc) (CocycleScale.real c ε hr) (sq_nonneg ε) (tuple c ε q hq ho) zero_lt_one
  refine ⟨P,hp,hk,fun g hg => ?_⟩
  rw [← linear c ε g]
  have h := (he g hg).trans_eq (coefficient c ε g F)
  exact h.trans (mul_le_mul_of_nonneg_right ((le_abs_self (D g)).trans
    (Finset.single_le_sum (f := fun a => |D a|) (fun a _ => abs_nonneg _) hg)) (sq_nonneg ε))

end
end Microstates.ScaledVariation
