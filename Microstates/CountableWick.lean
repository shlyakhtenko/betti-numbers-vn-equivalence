import Microstates.CyclicFamily
import Microstates.UniformCircle
import Microstates.GeneratorDensity
import Microstates.TraceOnto
import CStarAbsorption.NormalGNSOnto

namespace Microstates.CountableWick
open CStarAbsorption Complementation StageIdentification CanonicalTrace CyclicFamily
  MomentClosure FreeConjugation
open scoped ComplexOrder Classical
noncomputable section
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)
set_option maxHeartbeats 1800000
local notation "τ" => (state F)

def u (n : ℕ) := regular F (FreeGroup.of n)
def D (i : Option ℕ) := RegularBase.part ((regular F).comp (letter i))

theorem haar (n : ℕ) : UniformCircle.Haar τ (u n) := by
  intro k hk
  have ne : (FreeGroup.of n : F)^k ≠ 1 := by
    intro e
    let f : F →* Z := FreeGroup.lift fun _ => Multiplicative.ofAdd 1
    have h := congrArg f e
    rw [map_pow,map_one] at h
    have a := congrArg Multiplicative.toAdd h
    simp [f] at a
    exact hk a
  have eq : (u n).val^k = (regular F ((FreeGroup.of n)^k)).val :=
    congrArg Subtype.val (map_pow (regular F) _ _).symm
  rw [eq]
  exact groupVectorFunctional_regular_of_ne ne

theorem generator (i : Option ℕ) : (u (encode i)).val ∈ D i := by
  have h := RegularBase.mem ((regular F).comp (letter i)) (Multiplicative.ofAdd 1)
  change (regular F ((FreeGroup.of (encode i))^(1:ℤ))).val ∈ D i at h
  rw [zpow_one] at h
  exact h

theorem independent : Free (state F).positiveMap.toLinearMap
    (fun i => BoundedClosure.algebra τ (D i)) := by
  have hf := CyclicFamily.test τ (regular F) D (fun _ => RingDensity.dense _)
    (fun _ h => groupVectorFunctional_regular_of_ne h)
  exact WickJoint.freeClosure τ D hf

theorem family :
    ∃ s : ℕ → Alg F, (∀ n, IsSelfAdjoint (s n)) ∧
      (∀ n, WickChain.Standard (state F).positiveMap.toLinearMap (s n)) ∧
      (∀ i, s (encode i) ∈ close τ (D i)) ∧
      (∀ n (S : StarSubalgebra ℂ (Alg F)), s n ∈ close τ S ↔ (u n).val ∈ close τ S) ∧
      ∀ S : StarSubalgebra ℂ (Alg F), (∀ n, s n ∈ close τ S) → ∀ x, x ∈ close τ S := by
  have c := WickLimit.complete τ (traceGNSInclusion_surjective_of_normal
    (groupVonNeumannAlgebra F) τ (CanonicalTrace.normal F))
  choose s hs hw he using fun n => UniformCircle.convert_generator τ (u n) (haar n) c
  exact ⟨s,hs,hw,fun i => (he _ _).mpr (BoundedClosure.inc τ _ (generator i)),he,
    fun S h => GeneratorDensity.test S (fun n => (he n S).mp (h n))⟩

end
end Microstates.CountableWick
