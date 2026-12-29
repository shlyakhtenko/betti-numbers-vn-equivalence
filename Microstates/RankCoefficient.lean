import Microstates.RankGrouping
import Microstates.WickGeneration
import Microstates.SubgroupCopy
import CStarAbsorption.ReducedPolynomialCore

namespace Microstates.RankCoefficient
open CStarAbsorption Complementation StageIdentification CanonicalTrace CyclicFamily
  CountableWick FreeConjugation
open scoped ComplexOrder Classical
noncomputable section
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)
set_option maxHeartbeats 1600000

open RankGrouping
variable {I : Type} (f : I ↪ ℕ)
abbrev G (I : Type) := FreeGroup I

def incl : G I →* F := FreeGroup.map (fun i => 2*f i + 1)

theorem words (g : G I) : (regular F (incl f g)).val ∈ pieces none := by
  induction g using FreeGroup.induction_on with
  | C1 => rw [map_one,map_one]; exact (pieces none).one_mem
  | of i =>
    have e : incl f (FreeGroup.of i) = FreeGroup.of (2*f i+1) := by simp [incl]
    rw [e]
    exact RankGrouping.inc (i := none) (j := some (2*f i)) ⟨f i,rfl⟩
      (BoundedClosure.inc (state F) (D (some (2*f i))) (generator (some (2*f i))))
  | inv_of i ih =>
    rw [map_inv,map_inv]
    exact star_mem ih
  | mul g h hg hh =>
    rw [map_mul,map_mul]
    exact (pieces none).mul_mem hg hh

include f in
theorem coefficient :
    ∃ k : reducedGroupAlgebra (G I) →⋆ₐ[ℂ] Alg F,
      (∀ a, (state F).positiveMap (k a) = canonicalTrace (G I) a) ∧ k.range ≤ pieces none := by
  have hi : Function.Injective (incl f) := by
    apply FreeGroup.map_injective
    intro a b h
    dsimp at h
    exact f.injective (by omega)
  obtain ⟨l,_,ht,hl⟩ := SubgroupCopy.embedding (incl f) hi
  let k := l.comp (StarSubalgebra.inclusion (reducedGroupAlgebra_le_vonNeumann (G I)))
  refine ⟨k,fun a => ht _,?_⟩
  have sub : reducedPolynomialCore (G I) ≤ (pieces none).comap k := by
    apply StarAlgebra.adjoin_le
    rintro _ ⟨g,rfl⟩
    change l (regular (G I) g).val ∈ pieces none
    rw [hl]
    exact words f g
  rintro _ ⟨x,rfl⟩
  change x ∈ k ⁻¹' (pieces none : Set (Alg F))
  exact closure_minimal (s := Set.range (reducedPolynomialCore (G I)).subtype)
    (by rintro _ ⟨y,rfl⟩; exact sub y.property)
    ((closed none).preimage (WickGeneration.cont k)) (reducedPolynomialCore_dense (G I) x)

end
end Microstates.RankCoefficient
