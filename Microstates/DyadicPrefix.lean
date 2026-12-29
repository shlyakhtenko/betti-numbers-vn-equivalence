import Microstates.DyadicLimit
import Microstates.GridFactor
import Microstates.MeshBlock
import Microstates.PrefixLimit

namespace Microstates.DyadicPrefix
open SplitRefinement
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

def initial (t : ℝ) (n k : ℕ) :=
  product (fun i => exp (inc (path G w) t n i)) k

include ht
theorem mem (n k : ℕ) : initial G w t n k ∈ unitary (Alg (H G)) := by
  letI : NormedAlgebra ℚ (Alg (H G)) := .restrictScalars ℚ ℂ _
  refine SplitRefinement.unit _ ?_ _
  intro i
  exact exp_mem_unitary_of_mem_skewAdjoint
    (ProductGrid.skew G (mesh t n) w (strict ht n) (by simp) i)

theorem limit (k : ℕ) :
    Tendsto (fun n => J (initial G w t n (2^n*k))) atTop
      (𝓝 (J (DyadicLimit.V G w (k*t)).val)) := by
  by_cases hk : k = 0
  · subst k
    simp only [Nat.cast_zero,zero_mul,DyadicLimit.zero,initial,product]
    exact tendsto_const_nhds
  letI : Nontrivial (Alg (H G)) := ⟨1,0,fun h => by
    have e := (state (H G)).normalized
    rw [h,map_zero] at e
    exact zero_ne_one e⟩
  have hp : 0 < (k:ℝ)*t := by positivity
  let C := ‖BlockProduct.tr (state (H G))‖
  refine PrefixLimit.transfer (state (H G)) _ (fun n => (approx G w hp n).val) _
    (LocalSplit.cost k * (C * (2 * (k * (t * (2*‖w‖)^2)))^2 * C))
    (fun n => mem G w ht n _) (fun n => (approx G w hp n).property) ?_
    (DyadicLimit.limit G w hp)
  intro n
  have he := BlockSplit.estimate (state (H G)) _ (GridFactor.slice G m)
    (inc (path G w) t n) k (ProductGrid.free G m (mesh t n) (strict ht n) (by simp))
    (GridFactor.separateSlice G m) (GridFactor.inside G (mesh t n) w (strict ht n) (by simp))
    (ProductGrid.skew G (mesh t n) w (strict ht n) (by simp)) (2^n) _
    (fun i => MeshBlock.size _ k (show 0 ≤ Real.sqrt (t/2^n)*(2*‖w‖) by positivity)
      (DyadicUnitary.size G w ht n) i)
  rw [MeshBlock.group,MeshBlock.scale k n ht] at he
  exact he

theorem node (d k : ℕ) :
    Tendsto (fun n => J (initial G w t (d+n) (2^n*k))) atTop
      (𝓝 (J (DyadicLimit.V G w (mesh t d k)).val)) := by
  have h := limit G w (show 0 < t/2^d by positivity) k
  have e (n : ℕ) : mesh t (d+n) = mesh (t/2^d) n := by
    funext i
    rw [mesh,mesh,pow_add,div_div]
  simp only [initial,inc,e]
  exact h

end
end Microstates.DyadicPrefix
