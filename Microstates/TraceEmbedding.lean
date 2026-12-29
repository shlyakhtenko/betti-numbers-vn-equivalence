import Microstates.RegularImage

namespace Microstates.TraceEmbedding
open CStarAbsorption Complementation CanonicalTrace
open scoped Classical ComplexOrder
noncomputable section
variable {A G : Type} [Group G] [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (τ : FaithfulTracialState A) (v : G →* A)

theorem extend (hc : WickLimit.Complete τ)
    (adj : ∀ g, star (v g) = v g⁻¹)
    (ht : ∀ g, τ.positiveMap (v g) = if g = 1 then 1 else 0) :
    ∃ f : (groupVonNeumannAlgebra G).toStarSubalgebra →⋆ₐ[ℂ] A,
      Function.Injective f ∧ (∀ a, τ.positiveMap (f a) = groupVectorFunctional a.val) ∧
      (∀ g, f (regular G g).val = v g) ∧
      f.range = BoundedClosure.algebra τ (StarAlgebra.adjoin ℂ (Set.range v)) := by
  have hu (g : G) : v g ∈ unitary A :=
    ⟨by rw [adj,← map_mul,inv_mul_cancel,map_one],by rw [adj,← map_mul,mul_inv_cancel,map_one]⟩
  let w : G →* unitary A := {
    toFun g := ⟨v g,hu g⟩
    map_one' := Subtype.ext (map_one v)
    map_mul' g h := Subtype.ext (map_mul v g h) }
  exact RegularImage.extend τ w hc ht

end
end Microstates.TraceEmbedding
