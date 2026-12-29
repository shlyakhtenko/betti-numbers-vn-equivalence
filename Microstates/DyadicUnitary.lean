import Microstates.ProductGrid
import Microstates.DyadicMesh
import Microstates.DyadicTrace

namespace Microstates.DyadicUnitary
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

include ht

theorem size (n i : ℕ) :
    ‖delta G (mesh t n) w i‖ ≤ Real.sqrt (t/2^n) * (2 * ‖w‖) := by
  have ha : 0 ≤ mesh t n i := by unfold mesh; positivity
  have h := DriverPath.holder G w ha (strict ht n (Nat.lt_succ_self i))
  rw [DyadicMesh.length] at h
  rw [delta,norm_smul,Complex.norm_I,one_mul]
  exact h

theorem pair (n i : ℕ) :
    ‖delta G (mesh t n) w (2*i+1)‖ * ‖delta G (mesh t n) w (2*i)‖ ≤
      t/2^n * (2*‖w‖)^2 := by
  apply (mul_le_mul (size G w ht n (2*i+1)) (size G w ht n (2*i))
    (norm_nonneg _) (by positivity)).trans
  rw [← sq,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ t/2^n)]

def approx (ht : 0 < t) (n : ℕ) : unitary (Alg (H G)) := by
  letI : NormedAlgebra ℚ (Alg (H G)) := .restrictScalars ℚ ℂ _
  refine ⟨run (path G w) t n,SplitRefinement.unit _ ?_ _⟩
  intro i
  exact exp_mem_unitary_of_mem_skewAdjoint (skew G (mesh t n) w (strict ht n) (by simp) i)

omit ht in
def coeff (t : ℝ) := (‖BlockProduct.tr (state (H G))‖ * t * (2 * ‖w‖)^2)^2

theorem comparison (n : ℕ) :
    ‖(state (H G)).positiveMap ((approx G w ht (n+1)).val * star (approx G w ht n).val) - 1‖ ≤
      coeff G w t * (1/2:ℝ)^n := by
  letI : Nontrivial (Alg (H G)) := ⟨1,0,fun h => by
    have e := (state (H G)).normalized
    rw [h,map_zero] at e
    exact zero_ne_one e⟩
  change ‖(state (H G)).positiveMap (run (path G w) t (n+1) * star (run (path G w) t n)) - 1‖ ≤ _
  rw [DyadicMesh.split,DyadicMesh.combine (path G w) t n,coeff,← scale]
  exact ProductGrid.estimate G (mesh t (n+1)) w (strict ht (n+1)) (by simp)
    (2^n) _ (fun i _ => pair G w ht (n+1) i)

end
end Microstates.DyadicUnitary
