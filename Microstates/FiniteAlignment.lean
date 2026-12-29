import Microstates.RegularSlices
import Microstates.FinitePermutation
import Microstates.ProjectionConjugacy
import Microstates.FiniteBase
import Microstates.PairedLaw

namespace Microstates.FiniteAlignment
open CStarAbsorption Complementation StageIdentification CanonicalTrace Multiplicative
  CyclicRoot RegularSlices FreeICC PairedLaw
open scoped ComplexOrder Classical
noncomputable section
attribute [-instance] groupOperatorStarOrderedRing groupOperatorSpectralOrder
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)
variable {G B : Type} [Group G] [Group B] [Fintype B]
set_option maxHeartbeats 2000000

omit [Fintype B] in
theorem agree {A C : Type} [CStarAlgebra A] [CStarAlgebra C] (k m : A →⋆ₐ[ℂ] C)
    {S : Set A} (he : ∀ x ∈ S, k x = m x)
    {x} (hx : x ∈ Algebra.adjoin ℂ S) : k x = m x := by
  induction hx using Algebra.adjoin_induction with
  | mem a ha => exact he a ha
  | algebraMap c => exact (k.commutes c).trans (m.commutes c).symm
  | add a b _ _ ia ib => rw [map_add k,map_add m,ia,ib]
  | mul a b _ _ ia ib => rw [map_mul k,map_mul m,ia,ib]

theorem align (icc : ∀ x : G, x ≠ 1 → (conjugates x).Infinite)
    (l m : Alg B →⋆ₐ[ℂ] Alg G)
    (ht : ∀ x, (state G).positiveMap (l x) = (state G).positiveMap (m x)) :
    ∃ u : unitary (Alg G), ∀ x, u.val * l x * star u.val = m x := by
  obtain ⟨u,hu⟩ := FiniteConjugacy.conjugate icc (CopyDensity.units l) (CopyDensity.units m)
    (fun b => ht (regular B b).val)
  let k := (Unitary.conjStarAlgAut ℂ (Alg G) u : Alg G →⋆ₐ[ℂ] Alg G).comp l
  have he (b : B) : k (regular B b).val = m (regular B b).val := by
    change u.val * (CopyDensity.units l b).val * star u.val = (CopyDensity.units m b).val
    rw [hu,mul_assoc,u.property.2,mul_one]
  refine ⟨u,fun x => show k x = m x from ?_⟩
  have hx := (le_of_eq (FiniteBase.generated (state B) (regular B) ⊤
    (RegularBase.total B) (fun _ => trivial))) (show x ∈ (⊤ : StarSubalgebra ℂ (Alg B)).toSubalgebra from trivial)
  exact agree k m (by rintro _ ⟨b,rfl⟩; exact he b) hx

end
end Microstates.FiniteAlignment
