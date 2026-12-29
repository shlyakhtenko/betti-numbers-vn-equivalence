import Microstates.PrefixBound
import Microstates.RotatedGrid
import Microstates.MeshSample

namespace Microstates.PrefixTurn
open DyadicPrefix AdaptedLimit SplitRefinement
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

def sample (t : ℝ) (n : ℕ) (s : ℝ) := initial G w t n ⌊s / (t / 2^n)⌋₊

include ht

theorem node (n k : ℕ) : sample G w t n (mesh t n k) = initial G w t n k := by
  unfold sample mesh
  rw [mul_div_cancel_right₀ _ (by positivity : t / 2^n ≠ 0),Nat.floor_natCast]

theorem adapted (n k : ℕ) : initial G w t n k ∈ past G m (mesh t n k) := by
  induction k with
  | zero => exact (past G m _).one_mem
  | succ k ih =>
    have h := (strict ht n (Nat.lt_succ_self k)).le
    have hd (i : ℕ) (hi : i ≤ k+1) :
        path G w (mesh t n i) ∈ past G m (mesh t n (k+1)) :=
      driver G w (by unfold mesh; positivity) ((strict ht n).monotone hi)
    exact (past G m _).mul_mem
      (TimePast.exp_mem _ _ ((past G m _).smul_mem
        (sub_mem (hd _ le_rfl) (hd k (Nat.le_succ k))) Complex.I))
      (TimePast.mono _ _ h ih)

theorem sampled (n : ℕ) (s : ℝ) (hs : 0 ≤ s) : sample G w t n s ∈ past G m s :=
  TimePast.mono _ _ (MeshSample.spec ht n hs).2.1 (adapted G w ht n _)

def turn (ht : 0 < t) (n k : ℕ) (_ : G × Fin m) : unitary (Alg (H G)) :=
  ⟨initial G w t n k,DyadicPrefix.mem G w ht n k⟩

theorem bound (n k : ℕ) (i : G × Fin m) :
    ‖RotationBound.step (coord G) (mesh t n) (turn G w ht n) i k‖ ≤
      2 * Real.sqrt (mesh t n k) := by
  have h := strict ht n
  have hz : 0 ≤ mesh t n 0 := by simp
  simpa only [DyadicMesh.zero,sub_zero] using
    RotationBound.bound (state (H G)) _ _ (mesh t n) (turn G w ht n) (BrownianLaw.law G m)
      h hz (fun j _ => adapted G w ht n j)
      (fun j => DrivingField.X G m (mesh t n j) (mesh t n (j+1)))
      (fun j => DrivingField.standard G m (h (Nat.lt_succ_self j)))
      (fun j => DrivingField.symm G m (mesh t n j) (mesh t n (j+1)))
      (fun j => BrownianLaw.scaled G m (hz.trans (h.monotone (Nat.zero_le j)))
        (h (Nat.lt_succ_self j))) i k

end
end Microstates.PrefixTurn
