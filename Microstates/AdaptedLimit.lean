import Microstates.DyadicLimit
import Microstates.TimePast

namespace Microstates.AdaptedLimit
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


def past (m : ℕ) := TimePast.W (state (H G)) (DriverPath.coord G (m := m))

theorem driver {s : ℝ} (hs : 0 ≤ s) (he : s ≤ t) : path G w s ∈ past G m t := by
  apply TimePast.closed
  apply isClosed_closure.mem_of_tendsto (DriverPath.total G w s hs)
  filter_upwards with u
  apply subset_closure
  apply (past G m t).sum_mem
  intro i _
  rw [← Complex.coe_smul]
  exact (past G m t).smul_mem (TimePast.mem _ _ hs he i) _

theorem mesh_le (n i : ℕ) (h : i ≤ 2^n) (ht : 0 ≤ t) : mesh t n i ≤ t := by
  have a : (i:ℝ) ≤ 2^n := by exact_mod_cast h
  apply (mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ t / 2^n)).trans
  exact le_of_eq (by field_simp)

theorem finite (n : ℕ) : (approx G w ht n).val ∈ past G m t := by
  let B := past G m t
  have hd (i : ℕ) (hi : i ≤ 2^n) : path G w (mesh t n i) ∈ B :=
    driver G w (by unfold mesh; positivity) (mesh_le n i hi ht.le)
  suffices ∀ k ≤ 2^n, SplitRefinement.product (fun i => exp (inc (path G w) t n i)) k ∈ B
    from this _ le_rfl
  intro k hk
  induction k with
  | zero => exact B.one_mem
  | succ k ih =>
    have he := (Nat.le_succ k).trans hk
    exact B.mul_mem (TimePast.exp_mem _ _ (B.smul_mem (sub_mem (hd _ hk) (hd _ he)) _)) (ih he)

theorem adapted (t : ℝ) : (V G w t).val ∈ past G m t := by
  by_cases h : 0 < t
  · apply WickJoint.twice (state (H G)) (TimePast.raw (DriverPath.coord G (m := m)) t)
    apply (BoundedClosure.mem (state (H G)) (past G m t)).mpr
    apply isClosed_closure.mem_of_tendsto (DyadicLimit.limit G w h)
    filter_upwards with n
    exact subset_closure ⟨_,finite G w h n,rfl⟩
  have e : V G w t = 1 := dif_neg h
  simp only [e]
  exact (past G m t).one_mem

end
end Microstates.AdaptedLimit
