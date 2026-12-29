import Microstates.ClosureEquiv
import Microstates.ActionLaw

namespace Microstates.ClosureAction
open CStarAbsorption ClosureEquiv TraceGraph ActionLaw
open scoped ComplexOrder
noncomputable section
variable {A G : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [Group G] (τ : FaithfulTracialState A) (S : StarSubalgebra ℂ A)
local notation "N" => BoundedClosure.algebra τ S
local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)

def Preserves (e : N ≃⋆ₐ[ℂ] N) :=
  ∀ a : N, τ.positiveMap (e a).val = τ.positiveMap a.val

theorem distance (e : N ≃⋆ₐ[ℂ] N) (he : Preserves τ S e) (x y : N) :
    dist (J (e x).val) (J (e y).val) = dist (J x.val) (J y.val) := by
  let f := (BoundedClosure.algebra τ S).subtype.comp (e : N →⋆ₐ[ℂ] N)
  have hx : Maps f x.val (e x).val := ⟨x,rfl,rfl⟩
  have hy : Maps f y.val (e y).val := ⟨y,rfl,rfl⟩
  exact hx.distance hy he

theorem unique (e f : N ≃⋆ₐ[ℂ] N) (he : Preserves τ S e) (hf : Preserves τ S f)
    (h : ∀ x : S, e (into τ S x) = f (into τ S x)) : e = f := by
  apply StarAlgEquiv.ext
  intro x
  apply Subtype.ext
  apply traceHilbertInclusion_injective (faithfulTraceOfState τ)
  apply dist_eq_zero.mp
  apply le_antisymm _ dist_nonneg
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨a,ha,hd⟩ := (show x.val ∈ MomentClosure.close τ S from x.property) _ (half_pos hε)
  let y := into τ S ⟨a,ha⟩
  have dy : dist (J y.val) (J x.val) < ε/2 := by rw [dist_eq_norm,← map_sub]; exact hd
  refine (dist_triangle _ (J (e y).val) _).trans ?_
  rw [distance τ S e he,show e y = f y from h _,distance τ S f hf,dist_comm (J x.val)]
  linarith

theorem extend (hc : WickLimit.Complete τ) (α : Actions G S)
    (tr : ∀ (g : G) (x : S), τ.positiveMap (α g x).val = τ.positiveMap x.val) :
    ∃ β : Actions G N, (∀ g, Preserves τ S (β g)) ∧
      ∀ (g : G) (x : S), β g (into τ S x) = into τ S (α g x) := by
  choose e he agree using fun g => ClosureEquiv.extend τ S S hc (α g) (tr g)
  have one : e 1 = 1 := by
    apply unique τ S _ _ (he 1) (fun _ => rfl)
    intro x
    rw [agree,map_one,StarAlgEquiv.one_apply,StarAlgEquiv.one_apply]
  have mul (g h : G) : e (g*h) = e g * e h := by
    apply unique τ S _ _ (he _) (fun a => (he g (e h a)).trans (he h a))
    intro x
    rw [StarAlgEquiv.mul_apply,agree,agree,agree,map_mul,StarAlgEquiv.mul_apply]
  exact ⟨⟨⟨e,one⟩,mul⟩,he,agree⟩

end
end Microstates.ClosureAction
