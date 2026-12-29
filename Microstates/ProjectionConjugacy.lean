import Microstates.FiniteConjugacy
import Mathlib.Data.ZMod.Basic

/-! Equal trace projections give representations of the two element group
with the same character, via their symmetries. -/
namespace Microstates.ProjectionConjugacy
open scoped ComplexOrder
open CStarAbsorption Complementation CanonicalTrace StageIdentification FreeICC
noncomputable section
abbrev Two := Multiplicative (ZMod 2)
variable {A : Type} [CStarAlgebra A] (p : A) (hs : star p = p) (he : p*p = p)

include he in
theorem square : (1 - (p+p)) * (1 - (p+p)) = 1 := by
  rw [sub_mul,one_mul,mul_sub,mul_one,add_mul,mul_add,he]
  abel

def symmetry (hs : star p = p) (he : p*p = p) : unitary A :=
  ⟨1 - (p+p),by
    constructor <;> rw [star_sub,star_one,star_add,hs,square p he]⟩

def representation (hs : star p = p) (he : p*p = p) : Two →* unitary A where
  toFun b := if b = 1 then 1 else symmetry p hs he
  map_one' := if_pos rfl
  map_mul' := by
    intro x y
    by_cases hx : x = 1
    · subst x; simp
    by_cases hy : y = 1
    · subst y; simp
    have t : ∀ a b : Two, a ≠ 1 → b ≠ 1 → a*b = 1 := by decide
    rw [if_pos (t x y hx hy),if_neg hx,if_neg hy]
    exact Subtype.ext (square p he).symm

variable {G : Type} [Group G]
local instance : IsClosed (Alg G : Set (GroupHilbert G →L[ℂ] GroupHilbert G)) :=
  vonNeumann_norm_isClosed (groupVonNeumannAlgebra G)
local instance : StarOrderedRing (Alg G) := vonNeumannStarOrderedRing (groupVonNeumannAlgebra G)

theorem cancel {x y : A} (h : x+x = y+y) : x = y := by
  have e : (2 : ℂ) • x = (2 : ℂ) • y := by simpa only [two_smul] using h
  exact smul_right_injective A (by norm_num : (2 : ℂ) ≠ 0) e

theorem equal [PartialOrder A] (τ : FaithfulTracialState A)
    {a b : A} (sa : star a = a) (ea : a*a = a) (sb : star b = b) (eb : b*b = b)
    (h : τ.positiveMap a = τ.positiveMap b) (x : Two) :
    τ.positiveMap (representation a sa ea x).val =
      τ.positiveMap (representation b sb eb x).val := by
  by_cases hx : x = 1
  · subst x; rw [map_one,map_one]
  simp only [representation,MonoidHom.coe_mk,OneHom.coe_mk,if_neg hx,symmetry,
    map_sub,map_add,h]

theorem recover {a b : A} (sa : star a = a) (ea : a*a = a) (sb : star b = b) (eb : b*b = b)
    (u : unitary A) (hu : ∀ x, u.val*(representation a sa ea x).val =
      (representation b sb eb x).val*u.val) : u.val*a*star u.val = b := by
  have e := hu (Multiplicative.ofAdd (1 : ZMod 2))
  have ne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
  simp only [representation,MonoidHom.coe_mk,OneHom.coe_mk,if_neg ne,symmetry,
    mul_sub,sub_mul,mul_one,one_mul,mul_add,add_mul] at e
  have k : u.val*a = b*u.val := cancel (sub_right_inj.mp e)
  rw [k,mul_assoc,u.property.2,mul_one]

theorem conjugate (icc : ∀ x : G, x ≠ 1 → (conjugates x).Infinite)
    {a b : Alg G} (sa : star a = a) (ea : a*a = a) (sb : star b = b) (eb : b*b = b)
    (h : (state G).positiveMap a = (state G).positiveMap b) :
    ∃ u : unitary (Alg G), u.val * a * star u.val = b := by
  obtain ⟨u,hu⟩ := FiniteConjugacy.conjugate icc (representation a sa ea)
    (representation b sb eb) (equal (state G) sa ea sb eb h)
  exact ⟨u,recover sa ea sb eb u hu⟩

end
end Microstates.ProjectionConjugacy
