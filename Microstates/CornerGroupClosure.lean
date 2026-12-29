import Microstates.CornerRepresentation
import Microstates.CornerWord
import Microstates.MomentClosure

/-! Extend freeness from nonidentity group elements to the ambient L²
closure of their group algebra, retaining the corner normalization. -/
namespace Microstates.CornerGroupClosure
open CStarAbsorption CornerWord CornerRepresentation MomentClosure
open scoped ComplexOrder
noncomputable section
variable {A G : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Group G]
    (τ : FaithfulTracialState A) {p : A} (r : Rep (G := G) p)
local notation "t" => τ.positiveMap

def space : Set A := close τ (Submodule.span ℂ (Set.range r.val) : Set A)

theorem centeredTest (hp : t p ≠ 0) (ht : ∀ g, g ≠ 1 → t (r.val g) = 0)
    {x} (hx : x ∈ space τ r) (hz : t x = 0) (y : A)
    (h : ∀ g, g ≠ 1 → t (y * r.val g) = 0) : t (y*x) = 0 := by
  let z := y - (t (y*p) / t p) • (1 : A)
  have a : t (z*x) = 0 := by
    apply test τ hx
    intro b hb
    change b ∈ Submodule.span ℂ (Set.range r.val) at hb
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨g,rfl⟩ := hb
      dsimp only [z]
      rw [sub_mul,smul_mul_assoc,one_mul,map_sub,map_smul]
      by_cases e : g = 1
      · rw [e,r.one,smul_eq_mul,div_mul_cancel₀ _ hp,sub_self]
      · rw [ht g e,h g e,smul_zero,sub_zero]
    | zero => rw [mul_zero,map_zero]
    | add _ _ _ _ u v => rw [mul_add,map_add,u,v,add_zero]
    | smul c _ _ u => rw [mul_smul_comm,map_smul,u,smul_zero]
  dsimp only [z] at a
  rwa [sub_mul,smul_mul_assoc,one_mul,map_sub,map_smul,hz,smul_zero,sub_zero] at a

def pair (D : Set A) : Bool → Set A
  | false => D
  | true => space τ r

theorem extend {S : Bool → Set A} (hp : t p ≠ 0)
    (ht : ∀ g, g ≠ 1 → t (r.val g) = 0)
    (hs : ∀ g, g ≠ 1 → r.val g ∈ S true) (hf : Free τ S) :
    Free τ (pair τ r (S false)) := by
  have step (i : Bool) (x : A) (hx : x ∈ pair τ r (S false) i) (z : t x = 0)
      (y : A) (h : ∀ a ∈ S i, t a = 0 → t (y*a) = 0) : t (y*x) = 0 := by
    cases i
    · exact h x hx z
    · exact centeredTest τ r hp ht hx z y (fun g hg => h _ (hs g hg) (ht g hg))
  intro i x hx
  suffices a : ∀ y, (∀ b, Alternating τ S i b → t (y*b) = 0) → t (y*x) = 0 by
    simpa using a 1 (fun _ h => by rw [one_mul]; exact hf h)
  induction hx with
  | single i x hx z =>
    intro y h
    exact step i x hx z y (fun b hb bz => h _ (.single i b hb bz))
  | @cons i j w x hx z ne _ ih =>
    intro y h
    rw [← mul_assoc]
    apply ih
    intro a ha
    rw [τ.tracial,← mul_assoc]
    apply step i x hx z
    intro b hb bz
    rw [mul_assoc,τ.tracial a,mul_assoc]
    exact h _ (.cons b hb bz ne ha)

end
end Microstates.CornerGroupClosure
