import Microstates.RotationBound
import Microstates.CocyclePath

namespace Microstates.RotatedGrid
open CocyclePath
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
variable {G : Type} [Group G] {m : ℕ} (c : Fin m → G → GroupHilbert G)

variable (T : ℕ → ℝ)

def turn (k : ℕ) (i : G × Fin m) : unitary (Alg (H G)) :=
  ⟨U c (T k) i.1, CocyclePath.unit c _ _⟩

theorem free (ht : Monotone T) (hz : 0 ≤ T 0) :
    Free (state (H G)).positiveMap.toLinearMap
      (SuccessiveLayers.family (StepRotation.layer (AdaptedLimit.past G m)
        (coord G (m := m)) T (turn c T))) :=
  StepRotation.free _ _ _ _ _ (BrownianLaw.law G m) ht hz
    (fun k i => CocyclePath.adapted c (T k) i.1)

def sum (i : G × Fin m) (n : ℕ) :=
  ∑ k ∈ Finset.range n, star (U c (T k) i.1) *
    (coord G (T (k+1)) i - coord G (T k) i) * U c (T k) i.1

theorem bound (ht : StrictMono T) (hz : 0 ≤ T 0) (i : G × Fin m) (n : ℕ) :
    ‖sum c T i n‖ ≤ 2 * Real.sqrt (T n - T 0) :=
  RotationBound.bound (state (H G)) _ _ T (turn c T) (BrownianLaw.law G m)
    ht hz (fun k j => CocyclePath.adapted c (T k) j.1)
    (fun k => DrivingField.X G m (T k) (T (k+1)))
    (fun k => DrivingField.standard G m (ht (Nat.lt_succ_self k)))
    (fun k => DrivingField.symm G m (T k) (T (k+1)))
    (fun k => BrownianLaw.scaled G m (hz.trans (ht.monotone (Nat.zero_le k)))
      (ht (Nat.lt_succ_self k))) i n

end
end Microstates.RotatedGrid
