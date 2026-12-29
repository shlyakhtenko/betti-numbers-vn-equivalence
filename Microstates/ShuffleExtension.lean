import Microstates.ShuffleDiagram
import Microstates.AmalgamIso

namespace Microstates.ShuffleExtension
open CStarAbsorption Complementation StageIdentification CanonicalTrace PairAmalgam
  ShuffleDiagram Monoid.Coprod
open scoped ComplexOrder
noncomputable section
variable {B P Q G : Type} [Group B] [Group P] [Group Q] [Group G]
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)

set_option maxHeartbeats 5500000

def Fixed (f : B →* P) (e : Iso (T B) P) : Prop :=
  ∀ b, e.e (regular (T B) (inl b)).val = (regular P (f b)).val

theorem extendSide [Fintype B] [Countable P] [Countable Q]
    (m : Diagram B P Q G)
    (ha : Function.Injective m.a) (hb : Function.Injective m.b)
    (hp : Function.Injective m.p) (hq : Function.Injective m.q)
    (u : Iso (T B) P) (v : Iso (T B) Q)
    (hu : Fixed m.a u) (hv : Fixed m.b v) (l : ℕ) :
    ∃ (p : Iso (T B) G) (θ : Alg Q →⋆ₐ[ℂ] Alg G),
      (∀ a, (state G).positiveMap (θ a) = groupVectorFunctional a.val) ∧
      (∀ y, θ (regular Q y).val = (regular G (m.q y)).val) ∧
      ∀ x, p.e (regular (T B) (side l Sum.inl x)).val = θ (v.e (regular (T B) x).val) := by
  let n := diagram l B
  let E : ∀ i, Iso (sides (T B) (T B) i) (sides P Q i) := fun
    | false => u
    | true => v
  have hE : ∀ i d, (E i).e (regular (sides (T B) (T B) i) (base n.a n.b i d)).val =
      (regular (sides P Q i) (base m.a m.b i d)).val := by
    intro i d
    cases i
    · exact hu d
    · exact hv d
  obtain ⟨p,h⟩ := AmalgamIso.realize (base m.a m.b) (maps m.p m.q)
    (base n.a n.b) (maps n.p n.q) (fun | false => ha | true => hb)
    (fun | false => hp | true => hq) m.agree (n.p.comp n.a)
    (fun | false => fun _ => rfl | true => fun d => (n.agree d).symm)
    (PairAmalgam.extend m _) (PairAmalgam.extend n _) (generate m) (generate n) E hE
  exact ⟨p,h true⟩

end
end Microstates.ShuffleExtension
