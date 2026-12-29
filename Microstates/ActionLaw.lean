import Microstates.GraphConsistency

namespace Microstates.ActionLaw
open CStarAbsorption TimePast TraceGraph
open scoped ComplexOrder
noncomputable section
set_option maxHeartbeats 500000
variable {A G I : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [Group G] {τ : FaithfulTracialState A} {S : ℝ → I → A} {t : ℝ}

abbrev Actions (G : Type) [Group G] (D : StarSubalgebra ℂ A) := G →* (D ≃⋆ₐ[ℂ] D)

variable (f : G → (TimePast.W τ S t) →⋆ₐ[ℂ] A) (ad : ∀ (g : G) (x : (TimePast.W τ S t)), f g x ∈ (TimePast.W τ S t))
    (tr : ∀ (g : G) (x : (TimePast.W τ S t)), τ.positiveMap (f g x) = τ.positiveMap x.val)
    (gen : ∀ g h : G, ∀ r : ℝ, 0 ≤ r → r ≤ t → ∀ i : I,
      ∃ y z : A, Maps (f h) (S r i) y ∧ Maps (f g) y z ∧ Maps (f (g*h)) (S r i) z)

def restrict (g : G) : (TimePast.W τ S t) →⋆ₐ[ℂ] (TimePast.W τ S t) := (f g).codRestrict (W τ S t) (fun x => ad g x)

omit [Group G] in
include tr in
theorem injective (g : G) : Function.Injective (restrict f ad g) := by
  intro x y h
  apply Subtype.ext
  apply traceHilbertInclusion_injective (faithfulTraceOfState τ)
  apply dist_eq_zero.mp
  have hx : Maps (f g) x.val (f g x) := ⟨x,rfl,rfl⟩
  have hy : Maps (f g) y.val (f g y) := ⟨y,rfl,rfl⟩
  rw [← hx.distance hy (tr g),show f g x = f g y from congrArg Subtype.val h,dist_self]

include gen tr
theorem compose (g h : G) (x : (TimePast.W τ S t)) :
    restrict f ad g (restrict f ad h x) = restrict f ad (g*h) x := by
  let p := (f g).comp (restrict f ad h)
  have hp (a : (TimePast.W τ S t)) : τ.positiveMap (p a) = τ.positiveMap a.val :=
    (tr g (restrict f ad h a)).trans (tr h a)
  have agree (r : ℝ) (hr : 0 ≤ r) (ht : r ≤ t) (i : I) :
      ∃ z, Maps p (S r i) z ∧ Maps (f (g*h)) (S r i) z := by
    obtain ⟨y,z,⟨a,ha,e⟩,⟨b,hb,k⟩,w⟩ := gen g h r hr ht i
    have eq : restrict f ad h a = b := Subtype.ext (e.trans hb.symm)
    exact ⟨z,⟨a,ha,(congrArg (f g) eq).trans k⟩,w⟩
  have hm : Maps p x.val (p x) := ⟨x,rfl,rfl⟩
  have e := GraphConsistency.agree (τ := τ) (S := S) hp (tr (g*h)) le_rfl agree hm
  exact Subtype.ext (e.unique ⟨x,rfl,rfl⟩)

theorem identity (x : (TimePast.W τ S t)) : restrict f ad 1 x = x := by
  apply injective f ad tr 1
  rw [compose f ad tr gen,one_mul]

theorem bijective (g : G) : Function.Bijective (restrict f ad g) := by
  refine ⟨injective f ad tr g,fun x => ⟨restrict f ad g⁻¹ x,?_⟩⟩
  rw [compose f ad tr gen,mul_inv_cancel,identity f ad tr gen]

def action (tr : ∀ (g : G) (x : (TimePast.W τ S t)), τ.positiveMap (f g x) = τ.positiveMap x.val)
    (gen : ∀ g h : G, ∀ r : ℝ, 0 ≤ r → r ≤ t → ∀ i : I,
      ∃ y z : A, Maps (f h) (S r i) y ∧ Maps (f g) y z ∧ Maps (f (g*h)) (S r i) z) :
    G →* ((TimePast.W τ S t) ≃⋆ₐ[ℂ] (TimePast.W τ S t)) where
  toFun g := StarAlgEquiv.ofBijective (restrict f ad g) (bijective f ad tr gen g)
  map_one' := StarAlgEquiv.ext (identity f ad tr gen)
  map_mul' g h := StarAlgEquiv.ext fun x => (compose f ad tr gen g h x).symm

end
end Microstates.ActionLaw
