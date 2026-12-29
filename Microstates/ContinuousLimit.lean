import Microstates.DyadicContinuity
import Microstates.DyadicLimit

namespace Microstates.ContinuousLimit
open DyadicLimit
open DyadicUnitary Filter
open scoped Topology
open DyadicMesh NormedSpace DriverPath ProductGrid
open CStarAbsorption CanonicalTrace Complementation StageIdentification NoiseHost
  NoiseLower TimeIncrements TimeVectors FieldSeries FreeConjugation
open scoped ComplexOrder
noncomputable section
set_option maxHeartbeats 1600000
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)
variable (G : Type) [Group G] {m : ℕ}

variable (w : Space (G × Fin m)) {t : ℝ} (ht : 0 < t)

local notation "J" => traceHilbertInclusion (faithfulTraceOfState (state (H G)))

theorem base {A : Type} [CStarAlgebra A] (P : ℝ → A) (n : ℕ) :
    run P 0 n = 1 := by
  suffices ∀ k, SplitRefinement.product (fun i => exp (inc P 0 n i)) k = 1 from this _
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [SplitRefinement.product,ih]; simp [inc,mesh]

def radius (n : ℕ) (t : ℝ) :=
  Real.sqrt (2 * coeff G w t) * Real.sqrt (1/2) ^ n / (1 - Real.sqrt (1/2))

theorem estimate (n : ℕ) (t : ℝ) (h : 0 ≤ t) :
    dist (J (run (path G w) t n)) (J (V G w t).val) ≤ radius G w n t := by
  by_cases he : t = 0
  · simp only [he,base,DyadicLimit.zero]
    simp [radius,coeff]
  have ht := lt_of_le_of_ne h (Ne.symm he)
  have hd := dist_le_of_le_geometric_of_tendsto _ _
    (by rw [Real.sqrt_lt' (by norm_num)]; norm_num : Real.sqrt (1/2) < 1)
    (DyadicTrace.decay _ _ _ (comparison G w ht)) (limit G w ht) n
  exact hd

theorem continuous :
    ContinuousOn (fun t => J (V G w t).val) (Set.Ici 0) := by
  refine DyadicContinuity.approx _ (fun n t => J (run (path G w) t n)) _
    (radius G w) ?_ ?_ ?_ (estimate G w)
  · intro n
    have hp := DyadicContinuity.path (path G w) (2 * ‖w‖) (fun _ _ => DriverPath.holder G w)
    exact (traceHilbertInclusion_continuous _ (faithfulTraceOfState_continuous (state (H G)))).comp_continuousOn
      (DyadicContinuity.continuous _ hp n)
  · intro n
    unfold radius coeff
    fun_prop
  intro x
  have e := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg (1/2))
    (by rw [Real.sqrt_lt' (by norm_num)]; norm_num)
  simpa [radius] using ((e.const_mul (Real.sqrt (2 * coeff G w x))).div_const (1 - Real.sqrt (1/2)))

end
end Microstates.ContinuousLimit
