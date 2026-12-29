import Microstates.DyadicUnitary

namespace Microstates.DyadicLimit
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

theorem convergence :
    ∃ v : unitary (Alg (H G)), Tendsto (fun n => J (approx G w ht n).val) atTop (𝓝 (J v.val)) :=
  UnitaryLimit.exists_limit (groupVonNeumannAlgebra (H G)) (state (H G))
    (CanonicalTrace.normal (H G)) (approx G w ht)
    (DyadicTrace.cauchy _ _ _ (comparison G w ht))

def V (t : ℝ) : unitary (Alg (H G)) :=
  if h : 0 < t then (convergence G w h).choose else 1

theorem zero : V G w 0 = 1 := dif_neg (lt_irrefl _)

theorem limit : Tendsto (fun n => J (approx G w ht n).val) atTop (𝓝 (J (V G w t).val)) := by
  have e : V G w t = (convergence G w ht).choose := dif_pos ht
  simp only [e]
  exact (convergence G w ht).choose_spec

include ht in
theorem distance :
    dist (J (exp (Complex.I • path G w t))) (J (V G w t).val) ≤
      Real.sqrt (2 * coeff G w t) / (1 - Real.sqrt (1/2)) := by
  have h := DyadicTrace.initial _ _ _ (comparison G w ht) (limit G w ht)
  have e : (approx G w ht 0).val = exp (Complex.I • path G w t) := by
    change run (path G w) t 0 = _
    simp [run,SplitRefinement.product,inc,mesh,DriverPath.zero]
  simpa only [e] using h

theorem stable (n : ℕ) : (approx G w ht n).val ∈ NoiseKernel.K G := by
  let B := NoiseKernel.K G
  have step (i : ℕ) : exp (inc (path G w) t n i) ∈ B := by
    have e : inc (path G w) t n i ∈ B :=
      B.smul_mem (sub_mem (DriverPath.kernel G w _) (DriverPath.kernel G w _)) _
    refine WickJoint.twice (state (H G)) (NoiseKernel.partK G)
      (WickJoint.normClose _ B ?_)
    apply isClosed_closure.mem_of_tendsto (exp_series_hasSum_exp' (𝕂 := ℂ) (inc (path G w) t n i))
    filter_upwards with s
    exact subset_closure (B.sum_mem (fun k _ => B.smul_mem (B.pow_mem e k) _))
  suffices ∀ k, SplitRefinement.product (fun i => exp (inc (path G w) t n i)) k ∈ B from this _
  intro k
  induction k with
  | zero => exact B.one_mem
  | succ k ih => exact B.mul_mem (step k) ih

theorem kernel (t : ℝ) : (V G w t).val ∈ NoiseKernel.K G := by
  by_cases h : 0 < t
  · apply WickJoint.twice (state (H G)) (NoiseKernel.partK G)
    apply (BoundedClosure.mem (state (H G)) (NoiseKernel.K G)).mpr
    apply isClosed_closure.mem_of_tendsto (limit G w h)
    filter_upwards with n
    exact subset_closure ⟨_,stable G w h n,rfl⟩
  have e : V G w t = 1 := dif_neg h
  simp only [e]
  exact (NoiseKernel.K G).one_mem

end
end Microstates.DyadicLimit
