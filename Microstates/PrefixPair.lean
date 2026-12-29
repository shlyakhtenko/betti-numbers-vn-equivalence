import Microstates.PrefixTurn
import Microstates.NormPair
import Microstates.ProductFusion

namespace Microstates.PrefixPair
open PrefixTurn ProductFusion NormPair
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


def layers (m : ℕ) (t : ℝ) (n : ℕ) :=
  GridLaw.raw (past G m) (coord G (m := m)) (mesh t n)

def twists (ht : 0 < t) (n : ℕ) (p : ℕ × G × Fin m) :=
  PrefixTurn.turn G w ht n p.1 p.2

include ht
theorem trace (n : ℕ) {a b : Alg (H G)}
    (p : Paired (layers G m t n) (twists G w ht n) a b) :
    (state (H G)).positiveMap b = (state (H G)).positiveMap a :=
  GridLaw.trace (state (H G)) (past G m) (coord G) (mesh t n) (PrefixTurn.turn G w ht n)
    (BrownianLaw.law G m) (strict ht n).monotone (by simp)
    (fun k _ => PrefixTurn.adapted G w ht n k) p

theorem letter (n k : ℕ) (i : G × Fin m) :
    Pair (layers G m t n) (twists G w ht n)
      (coord G (mesh t n (k+1)) i - coord G (mesh t n k) i)
      (star (initial G w t n k) * (coord G (mesh t n (k+1)) i - coord G (mesh t n k) i)
        * initial G w t n k) :=
  NormPair.lift (Paired.letter (i := some (k,i))
    (StarAlgebra.subset_adjoin ℂ {coord G (mesh t n (k+1)) i - coord G (mesh t n k) i}
      (Set.mem_singleton _)))

variable (v : Space (G × Fin m))
theorem increment (n k : ℕ) :
    Pair (layers G m t n) (twists G w ht n) (inc (path G v) t n k)
      (turned (inc (path G w) t n) (inc (path G v) t n) k) := by
  let a := initial G w t n k
  let x := path G v (mesh t n (k+1)) - path G v (mesh t n k)
  have h : Pair (layers G m t n) (twists G w ht n) x (star a * x * a) := by
    have hs : HasSum (fun i => v i • (coord G (mesh t n (k+1)) i - coord G (mesh t n k) i)) x := by
      have h0 : 0 ≤ mesh t n k := by unfold mesh; positivity
      have hp := strict ht n (Nat.lt_succ_self k)
      rw [show x = DriverPath.step G v h0 hp from DriverPath.diff G v h0 hp]
      exact DriverPath.series G v h0 hp
    refine NormPair.pass (fun s => NormPair.sum s ?_) hs ((hs.mul_left (star a)).mul_right a)
    intro i
    rw [← Complex.coe_smul,mul_smul_comm,smul_mul_assoc]
    exact (letter G w ht n k i).smul _
  have he := h.smul Complex.I
  rw [← smul_mul_assoc,← mul_smul_comm] at he
  exact he

theorem product_pair (n k : ℕ) :
    Pair (layers G m t n) (twists G w ht n) (left (inc (path G v) t n) k)
      (left (turned (inc (path G w) t n) (inc (path G v) t n)) k) := by
  induction k with
  | zero => exact NormPair.unit
  | succ k ih => exact (increment G w ht v n k).exponential.mul ih

end
end Microstates.PrefixPair
