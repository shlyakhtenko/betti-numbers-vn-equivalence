import Microstates.PairAmalgam
import Microstates.AmalgamIso
import Microstates.RingDensity

namespace Microstates.PairIso
open CStarAbsorption Complementation StageIdentification CanonicalTrace PairAmalgam StageDensity
open scoped ComplexOrder
noncomputable section
variable {B P Q R G H : Type} [Group B] [Group P] [Group Q] [Group R] [Group G] [Group H]
local instance (D : Type) [Group D] :
    IsClosed (Alg D : Set (GroupHilbert D →L[ℂ] GroupHilbert D)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra D)
local instance (D : Type) [Group D] : StarOrderedRing (Alg D) :=
  vonNeumannStarOrderedRing (groupVonNeumannAlgebra D)

set_option maxHeartbeats 4000000

theorem transfer [Fintype B] [Countable P] [Countable Q]
    (m : Diagram B P Q G) (n : Diagram B P R H)
    (ha : Function.Injective m.a) (hb : Function.Injective m.b)
    (hp : Function.Injective m.p) (hq : Function.Injective m.q)
    (same : n.a = m.a) (e : Iso R Q)
    (fix : ∀ d, e.e (regular R (n.b d)).val = (regular Q (m.b d)).val) :
    ∃ p : Iso H G,
      (∀ x, ThreeSteps.gap (state G) (p.e (regular H (n.p x)).val) (regular G (m.p x)).val = 0) ∧
      ∀ x y, ThreeSteps.gap (state G) (p.e (regular H (n.q x)).val) (regular G (m.q y)).val =
        ThreeSteps.gap (state Q) (e.e (regular R x).val) (regular Q y).val := by
  let E : ∀ i, Iso (sides P R i) (sides P Q i) := fun
    | false => (⟨StarAlgEquiv.refl,fun _ => rfl⟩ : Iso P P)
    | true => e
  have hE : ∀ i d, (E i).e (regular (sides P R i) (base n.a n.b i d)).val =
      (regular (sides P Q i) (base m.a m.b i d)).val := by
    intro i d
    cases i
    · rw [same]
      rfl
    · exact fix d
  obtain ⟨p,h⟩ := AmalgamIso.extend (base m.a m.b) (maps m.p m.q)
    (base n.a n.b) (maps n.p n.q) (fun | false => ha | true => hb)
    (fun | false => hp | true => hq) m.agree (n.p.comp n.a)
    (fun | false => fun _ => rfl | true => fun d => (n.agree d).symm)
    (extend m _) (extend n _) (generate m) (generate n) E hE
  refine ⟨p,?_,?_⟩
  · intro x
    refine (h false x x).trans ?_
    change dist (column (regular P x).val) (groupDelta x) = 0
    rw [on_group,dist_self]
  · intro x y
    refine (h true x y).trans ?_
    rw [RingDensity.gap_column,on_group,dist_comm]
    rfl

end
end Microstates.PairIso
