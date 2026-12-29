import Microstates.ActionCandidate
import Microstates.FusionLimit

namespace Microstates.DriverShift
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
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1600000
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)
variable {G : Type} [Group G] {m : ℕ} (c : Fin m → G → GroupHilbert G)
local notation "J" => traceHilbertInclusion (faithfulTraceOfState (state (H G)))




variable (hc : ∀ j, IsRegularCocycle (c j)) (g h : G)
include hc

theorem weights (i : G × Fin m) :
    (weight c (g*h) - weight c g) (g*i.1,i.2) = weight c h i := by
  change (c i.2 (g*h) (g*i.1)).re - (c i.2 g (g*i.1)).re = (c i.2 h i.1).re
  rw [hc i.2]
  simp only [lp.coeFn_add,Pi.add_apply,leftRegular_apply,inv_mul_cancel_left,Complex.add_re,add_sub_cancel_left]

theorem translate {t : ℝ} (ht : 0 ≤ t) :
    act G g (path G (weight c h) t) = path G (weight c (g*h) - weight c g) t := by
  let e : G × Fin m ≃ G × Fin m := (Equiv.mulLeft g).prodCongr (Equiv.refl _)
  have a := (DriverPath.total G (weight c h) t ht).map (act G g)
    (StarAlgEquiv.isometry (act G g)).continuous
  have b := e.hasSum_iff.mpr (DriverPath.total G (weight c (g*h) - weight c g) t ht)
  apply HasSum.unique a
  have eq (i : G × Fin m) :
      act G g (weight c h i • coord G t i) =
        (weight c (g*h) - weight c g) (e i) • coord G t (e i) := by
    change _ = (weight c (g*h) - weight c g) (g*i.1,i.2) • coord G t (g*i.1,i.2)
    rw [weights c hc,← Complex.coe_smul,map_smul,ShiftPast.shift,Complex.coe_smul]
  simpa only [Function.comp_def,eq] using b

theorem grid {t : ℝ} (ht : 0 < t) (n : ℕ) :
    act G g (run (path G (weight c h)) t n) =
      run (path G (weight c (g*h) - weight c g)) t n := by
  have hm (i : ℕ) : 0 ≤ mesh t n i := by unfold mesh; positivity
  have eq (i : ℕ) : act G g (exp (inc (path G (weight c h)) t n i)) =
      exp (inc (path G (weight c (g*h) - weight c g)) t n i) := by
    rw [map_exp_of_mem_ball (𝕂 := ℂ) _ (StarAlgEquiv.isometry (act G g)).continuous _
      (by rw [expSeries_radius_eq_top]; exact edist_lt_top _ _),inc,inc,map_smul (act G g) Complex.I,map_sub,
      translate c hc g h (hm _),translate c hc g h (hm _)]
  unfold run
  generalize (2^n : ℕ) = k
  induction k with
  | zero => simp [SplitRefinement.product]
  | succ k ih => rw [SplitRefinement.product,SplitRefinement.product,map_mul,ih,eq]

end
end Microstates.DriverShift
