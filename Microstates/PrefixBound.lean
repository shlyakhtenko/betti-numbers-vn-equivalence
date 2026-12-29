import Microstates.DyadicPrefix

namespace Microstates.PrefixBound
open DyadicPrefix SplitRefinement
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

include ht
theorem step (n k : ℕ) (hk : k ≤ 2^n) :
    ‖(state (H G)).positiveMap (initial G w t (n+1) (2*k) *
      star (initial G w t n k)) - 1‖ ≤ coeff G w t * (1/2:ℝ)^n := by
  letI : Nontrivial (Alg (H G)) := ⟨1,0,fun h => by
    have e := (state (H G)).normalized
    rw [h,map_zero] at e
    exact zero_ne_one e⟩
  have e : initial G w t n k = product (coarse
      (fun i => inc (path G w) t (n+1) (2*i+1))
      (fun i => inc (path G w) t (n+1) (2*i))) k := by
    unfold initial
    congr 1
    funext i
    rw [coarse,inc,inc,inc,← smul_add,sub_add_sub_cancel,
      show 2*i+1+1 = 2*(i+1) by omega,even,even]
  rw [e,initial,DyadicMesh.pair,coeff,← DyadicMesh.scale]
  refine (ProductGrid.estimate G (mesh t (n+1)) w (strict ht (n+1)) (by simp)
    k _ (fun i _ => DyadicUnitary.pair G w ht (n+1) i)).trans ?_
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity)

theorem uniform (d k : ℕ) (hk : k ≤ 2^d) :
    dist (J (initial G w t d k)) (J (DyadicLimit.V G w (mesh t d k)).val) ≤
      Real.sqrt (2*(coeff G w t * (1/2:ℝ)^d)) / (1 - Real.sqrt (1/2)) := by
  let u : ℕ → unitary (Alg (H G)) := fun n =>
    ⟨initial G w t (d+n) (2^n*k),DyadicPrefix.mem G w ht _ _⟩
  have h (n : ℕ) : ‖(state (H G)).positiveMap ((u (n+1)).val * star (u n).val) - 1‖ ≤
      coeff G w t * (1/2:ℝ)^d * (1/2:ℝ)^n := by
    have he := step G w ht (d+n) (2^n*k) (by
      rw [add_comm d,pow_add]
      exact Nat.mul_le_mul_left _ hk)
    simp only [u,pow_succ' 2 n,mul_assoc,← pow_add]
    exact he
  have he := DyadicTrace.initial (state (H G)) u _ h (node G w ht d k)
  simpa only [u,Nat.add_zero,pow_zero,one_mul] using he

end
end Microstates.PrefixBound
