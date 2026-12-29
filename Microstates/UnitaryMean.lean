import Microstates.TraceEuler
import Microstates.GridFactor
import Microstates.DriverVariance
import Microstates.EulerScalar
import Microstates.DyadicLimit

namespace Microstates.UnitaryMean
open BlockProduct DyadicLimit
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

theorem scalar (s a : ℝ) (n : ℕ) :
    (1:ℂ) + 1/2 * (-((s/2^n : ℝ):ℂ) * (a:ℂ)^2) = EulerScalar.z (s*a^2/2) n := by
  unfold EulerScalar.z
  push_cast
  ring

theorem converge :
    Tendsto (fun n => (state (H G)).positiveMap (approx G w ht n).val) atTop
      (𝓝 (Complex.exp (-((t * ‖w‖^2 / 2 : ℝ) : ℂ)))) := by
  letI : Nontrivial (Alg (H G)) := ⟨1,0,fun h => by
    have e := (state (H G)).normalized
    rw [h,map_zero] at e
    exact zero_ne_one e⟩
  letI : NormedAlgebra ℚ (Alg (H G)) := .restrictScalars ℚ ℂ _
  apply EulerScalar.limit t (2*‖w‖) ‖tr (state (H G))‖ _ ht.le (by positivity)
  intro n hn
  have h0 : 0 ≤ mesh t n 0 := by simp
  have hs (i) := ProductGrid.skew G (mesh t n) w (strict ht n) h0 i
  refine TraceEuler.accumulate (state (H G)) (fun i => exp (delta G (mesh t n) w i))
    (fun i => exp_mem_unitary_of_mem_skewAdjoint (hs i))
    (GridFactor.factor G (mesh t n) w (strict ht n) h0)
    _ hn _ ?_ (2^n)
  intro i
  obtain ⟨hz,hv⟩ := DriverVariance.increment G w ht n i
  have h := TraceEuler.localError (state (H G)) (x := inc (path G w) t n i) (hs i) hz
  rw [hv,scalar] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (DyadicUnitary.size G w ht n i) 3)
    (norm_nonneg (tr (state (H G)))))

theorem mean (t : ℝ) (h : 0 ≤ t) :
    (state (H G)).positiveMap (V G w t).val =
      Complex.exp (-((t * ‖w‖^2 / 2 : ℝ) : ℂ)) := by
  by_cases he : t = 0
  · simp only [he,DyadicLimit.zero]
    simpa using (state (H G)).normalized
  have ht := lt_of_le_of_ne h (Ne.symm he)
  have d := (tendsto_const_nhds (x := traceHilbertInclusion
    (faithfulTraceOfState (state (H G))) 1)).inner (𝕜 := ℂ) (DyadicLimit.limit G w ht)
  apply tendsto_nhds_unique _ (converge G w ht)
  simpa only [traceHilbertInclusion_inner,star_one,one_mul] using d

end
end Microstates.UnitaryMean
