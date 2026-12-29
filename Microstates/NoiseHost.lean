import Microstates.FreeNoise
import Microstates.GroupDimension

namespace Microstates.NoiseHost
open Monoid FreeConjugation CStarAbsorption CanonicalTrace Complementation StageIdentification
open scoped ComplexOrder Classical
noncomputable section
set_option maxHeartbeats 1800000
variable (G : Type) [Group G]

def groups (G : Type) : Option ℕ → Type
  | none => G
  | some _ => Multiplicative ℤ

instance group (i : Option ℕ) : Group (groups G i) := by
  cases i
  · exact ‹Group G›
  · exact inferInstanceAs (Group (Multiplicative ℤ))

abbrev H := CoprodI (groups G)
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)

def base : G →* H G := FreeNoise.letter (groups G) none
def cyclic (i : ℕ) : Multiplicative ℤ →* H G := FreeNoise.letter (groups G) (some i)
def image := (GroupDimension.left (H G)).comp (base G)
def circle (i : ℕ) := regular (H G) (cyclic G i (Multiplicative.ofAdd 1))
def part (i : Option ℕ) :=
  RegularBase.part ((regular (H G)).comp (FreeNoise.letter (groups G) i))
def pieces (i : Option ℕ) := BoundedClosure.algebra (state (H G)) (part G i)

theorem faithful : Function.Injective (base G) :=
  CoprodI.of_injective (M := groups G) none

theorem inv (g : G) : star (image G g) = image G g⁻¹ := by
  change star (CutColumn.unit (base G g)) = CutColumn.unit (base G g⁻¹)
  rw [CutPair.inv, map_inv]

theorem reg [DecidableEq G] (g : G) :
    (state (H G)).positiveMap (image G g) = if g = 1 then 1 else 0 := by
  by_cases h : g = 1
  · rw [h, map_one, if_pos rfl]
    exact (state (H G)).normalized
  rw [if_neg h]
  exact groupVectorFunctional_regular_of_ne (show base G g ≠ 1 from
    fun e => h (faithful G (e.trans (map_one _).symm)))

theorem haar (i : ℕ) : UniformCircle.Haar (state (H G)) (circle G i) := by
  intro k hk
  have hin : Function.Injective (cyclic G i) := CoprodI.of_injective (M := groups G) (some i)
  have ne : cyclic G i (Multiplicative.ofAdd 1) ^ k ≠ 1 := by
    rw [← map_pow]
    intro h
    have e := hin (h.trans (map_one _).symm)
    have hz := congrArg Multiplicative.toAdd e
    simp [hk] at hz
  have eq : (circle G i).val ^ k =
      (regular (H G) (cyclic G i (Multiplicative.ofAdd 1) ^ k)).val :=
    congrArg Subtype.val (map_pow (regular (H G)) _ _).symm
  rw [eq]
  exact groupVectorFunctional_regular_of_ne ne

theorem independent : Free (state (H G)).positiveMap.toLinearMap (pieces G) := by
  have hf := FreeNoise.test (groups G) (state (H G)) (regular (H G)) (part G)
    (fun _ => RingDensity.dense _) (fun _ h => groupVectorFunctional_regular_of_ne h)
  exact WickJoint.freeClosure (state (H G)) (part G) hf

end
end Microstates.NoiseHost
