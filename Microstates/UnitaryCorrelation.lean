import Microstates.MixedIncrement

namespace Microstates.UnitaryCorrelation
open BlockPast SplitRefinement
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

variable (z : Space (G × Fin m))

theorem converge :
    Tendsto (fun n => (state (H G)).positiveMap (star (approx G w ht n).val * (approx G z ht n).val)) atTop
      (𝓝 (Complex.exp (-((t * ‖z-w‖^2 / 2 : ℝ) : ℂ)))) := by
  letI : Nontrivial (Alg (H G)) := ⟨1,0,fun h => by
    have e := (state (H G)).normalized
    rw [h,map_zero] at e
    exact zero_ne_one e⟩
  letI : NormedAlgebra ℚ (Alg (H G)) := .restrictScalars ℚ ℂ _
  apply EulerScalar.limit t (4*(‖w‖+‖z‖)) ‖tr (state (H G))‖ _ ht.le (by positivity)
  intro n hn
  have h0 : 0 ≤ mesh t n 0 := by simp
  have hm (u : Space (G × Fin m)) (i : ℕ) :=
    BlockPast.exponential _ _ (GridFactor.inside G (mesh t n) u (strict ht n) h0 i)
  have hs (u : Space (G × Fin m)) (i : ℕ) :=
    exp_mem_unitary_of_mem_skewAdjoint (ProductGrid.skew G (mesh t n) u (strict ht n) h0 i)
  exact MixedProduct.estimate (state (H G)) (family G m (mesh t n)) (GridFactor.slice G m)
    (fun i => exp (delta G (mesh t n) w i)) (fun i => exp (delta G (mesh t n) z i))
    (ProductGrid.free G m (mesh t n) (strict ht n) h0) (GridFactor.separateSlice G m)
    (hm w) (hm z) (hs w) (hs z) _ hn _ (MixedIncrement.localBound G w ht z n) (2^n)

theorem correlation (t : ℝ) (h : 0 ≤ t) :
    (state (H G)).positiveMap (star (V G w t).val * (V G z t).val) =
      Complex.exp (-((t * ‖z-w‖^2 / 2 : ℝ) : ℂ)) := by
  by_cases he : t = 0
  · simp only [he,DyadicLimit.zero]
    simpa using (state (H G)).normalized
  have ht := lt_of_le_of_ne h (Ne.symm he)
  have d := (DyadicLimit.limit G w ht).inner (𝕜 := ℂ) (DyadicLimit.limit G z ht)
  apply tendsto_nhds_unique _ (converge G w ht z)
  simpa only [traceHilbertInclusion_inner] using d

end
end Microstates.UnitaryCorrelation
