import Microstates.Twist

namespace Microstates.NoiseKernel
open Monoid CStarAbsorption CanonicalTrace Complementation StageIdentification
  NoiseHost BoundedClosure MomentClosure
open scoped ComplexOrder Classical
noncomputable section
set_option maxHeartbeats 1500000
variable (G : Type) [Group G]
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)
local notation "τ" => (state (H G))

def split : ∀ i, groups G i →* G
  | none => MonoidHom.id G
  | some _ => 1

def retract : H G →* G := CoprodI.lift (split G)

theorem project (g : G) : retract G (base G g) = g :=
  CoprodI.lift_of (split G) (i := none) g

theorem erase (i : ℕ) (k : Multiplicative ℤ) : retract G (cyclic G i k) = 1 :=
  CoprodI.lift_of (split G) (i := some i) k

def rep := (regular (H G)).comp (retract G).ker.subtype
def partK := RegularBase.part (rep G)
def K := algebra τ (partK G)

theorem noise_mem (i : ℕ) : NoiseLower.noise G i ∈ K G := by
  let f : Multiplicative ℤ →* (retract G).ker :=
    (cyclic G i).codRestrict (retract G).ker (erase G i)
  have le : part G (some i) ≤ partK G := by
    intro a ha
    exact RegularBase.mono (rep G) f (show a.val ∈ RingDensity.closureOf ((rep G).comp f) from ha)
  intro ε he
  obtain ⟨a,ha,h⟩ := NoiseLower.mem G i ε he
  exact ⟨a,le ha,h⟩

theorem orthogonal (g : G) (hg : g ≠ 1) (x : Alg (H G)) (hx : x ∈ K G) :
    (state (H G)).positiveMap (x * image G g) = 0 := by
  rw [(state (H G)).tracial]
  refine MomentClosure.test τ (S := partK G) hx _ ?_
  intro a ha
  refine AlternatingTrace.vanish τ (rep G) (RingDensity.dense _) ha _ ?_
  intro k
  change (state (H G)).positiveMap ((regular (H G) (base G g)).val * (regular (H G) k.val).val) = 0
  have e : (regular (H G) (base G g)).val * (regular (H G) k.val).val =
      (regular (H G) (base G g * k.val)).val :=
    congrArg Subtype.val (map_mul (regular (H G)) _ _).symm
  rw [e]
  apply groupVectorFunctional_regular_of_ne
  intro h
  have eq := congrArg (retract G) h
  rw [map_mul,project,show retract G k.val = 1 from k.property,mul_one,map_one] at eq
  exact hg eq

theorem trace [DecidableEq G] (V : G → Alg (H G)) (h : Twist.Law (image G) V)
    (hv : ∀ g, V g ∈ K G) (g : G) :
    (state (H G)).positiveMap (Twist.rep (image G) V h g) =
      (state (H G)).positiveMap (image G g) := by
  change (state (H G)).positiveMap (V g * image G g) = _
  by_cases e : g = 1
  · rw [e,Twist.one _ _ h,one_mul]
  rw [orthogonal G g e _ (hv g),reg,if_neg e]

end
end Microstates.NoiseKernel
