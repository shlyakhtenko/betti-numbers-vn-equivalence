import Microstates.AdaptedLimit

namespace Microstates.DyadicSpan
open DyadicLimit BoundedClosure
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

def nodes (m : ℕ) (t : ℝ) := {x : Alg (H G) | ∃ d k : ℕ, k ≤ 2^d ∧
  ∃ i : G × Fin m, coord G (mesh t d k) i = x}

def raw (m : ℕ) (t : ℝ) := StarAlgebra.adjoin ℂ (nodes G m t)
def span (m : ℕ) (t : ℝ) := algebra (state (H G)) (raw G m t)

theorem closed {x : Alg (H G)} (hx : x ∈ closure (span G m t : Set (Alg (H G)))) :
    x ∈ span G m t :=
  WickJoint.twice (state (H G)) (raw G m t) (WickJoint.normClose (state (H G)) _ hx)

theorem exponential {x : Alg (H G)} (hx : x ∈ span G m t) :
    exp x ∈ span G m t := by
  apply closed
  apply isClosed_closure.mem_of_tendsto (exp_series_hasSum_exp' (𝕂 := ℂ) x)
  filter_upwards with u
  exact subset_closure ((span G m t).sum_mem (fun i _ =>
    (span G m t).smul_mem ((span G m t).pow_mem hx i) _))

include ht
theorem driver (n k : ℕ) (hk : k ≤ 2^n) :
    path G w (mesh t n k) ∈ span G m t := by
  apply closed
  apply isClosed_closure.mem_of_tendsto
    (DriverPath.total G w (mesh t n k) (by unfold mesh; positivity))
  filter_upwards with u
  apply subset_closure
  apply (span G m t).sum_mem
  intro i _
  rw [← Complex.coe_smul]
  exact (span G m t).smul_mem (BoundedClosure.inc (state (H G)) (raw G m t)
    (StarAlgebra.subset_adjoin ℂ (nodes G m t) ⟨n,k,hk,i,rfl⟩)) _

theorem finite (n : ℕ) : (approx G w ht n).val ∈ span G m t := by
  let B := span G m t
  suffices ∀ k ≤ 2^n, SplitRefinement.product (fun i => exp (inc (path G w) t n i)) k ∈ B
    from this _ le_rfl
  intro k hk
  induction k with
  | zero => exact B.one_mem
  | succ k ih =>
    have he := (Nat.le_succ k).trans hk
    exact B.mul_mem (exponential G (B.smul_mem
      (sub_mem (driver G w ht n _ hk) (driver G w ht n _ he)) _)) (ih he)

theorem dense : (V G w t).val ∈ span G m t := by
  apply WickJoint.twice (state (H G)) (raw G m t)
  apply (BoundedClosure.mem (state (H G)) (span G m t)).mpr
  apply isClosed_closure.mem_of_tendsto (DyadicLimit.limit G w ht)
  filter_upwards with n
  exact subset_closure ⟨_,finite G w ht n,rfl⟩

end
end Microstates.DyadicSpan
