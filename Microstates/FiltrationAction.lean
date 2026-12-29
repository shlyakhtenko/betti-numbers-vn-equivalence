import Microstates.ClosureAction
import Microstates.UnionAction

namespace Microstates.FiltrationAction
open CStarAbsorption UnionAction ActionLaw
open scoped ComplexOrder
noncomputable section
variable {A G : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [Group G] (τ : FaithfulTracialState A) {W : ℝ → StarSubalgebra ℂ A} (hm : Monotone W)

abbrev total := BoundedClosure.algebra τ (stages hm)

def embed (t : ℝ) : W t →⋆ₐ[ℂ] total τ hm :=
  (ClosureEquiv.into τ (stages hm)).comp (inc hm t)

theorem contains (t : ℝ) : W t ≤ total τ hm :=
  fun _ hx => BoundedClosure.inc τ (stages hm) ⟨t,hx⟩

theorem least {B : StarSubalgebra ℂ A} (hb : BoundedClosure.algebra τ B ≤ B)
    (h : ∀ t ≥ 0, W t ≤ B) : total τ hm ≤ B := by
  intro x hx
  apply hb
  intro ε he
  obtain ⟨a,⟨t,ha⟩,e⟩ := hx ε he
  exact ⟨a,h (max 0 t) (le_max_left _ _) (hm (le_max_right _ _) ha),e⟩

variable (α : ∀ t, Actions G (W t))
def Extends (β : Actions G (total τ hm)) :=
  (∀ (g : G) (x : total τ hm), τ.positiveMap (β g x).val = τ.positiveMap x.val) ∧
    ∀ (g : G) (t : ℝ) (x : W t), β g (embed τ hm t x) = embed τ hm t (α t g x)

theorem extend (hc : Compatible hm α) (complete : WickLimit.Complete τ)
    (tr : ∀ (t : ℝ) (g : G) (x : W t), τ.positiveMap (α t g x).val = τ.positiveMap x.val) :
    ∃ β : Actions G (total τ hm), Extends τ hm α β := by
  obtain ⟨β,hb,he⟩ := ClosureAction.extend τ (stages hm) complete (UnionAction.action hm α hc)
    (UnionAction.trace hm α hc τ tr)
  refine ⟨β,hb,fun g t x => ?_⟩
  exact (he g (inc hm t x)).trans
    (congrArg (ClosureEquiv.into τ (stages hm)) (agrees hm α hc g t x))

variable {β : Actions G (total τ hm)}

theorem subInvariant (h : Extends τ hm α β) (t : ℝ) {B : StarSubalgebra ℂ A}
    (hin : B ≤ W t) (stable : ∀ (k : G) (a : W t), a.val ∈ B → (α t k a).val ∈ B)
    (g : G) (x : total τ hm) : (β g x).val ∈ B ↔ x.val ∈ B := by
  have step (k : G) (y : total τ hm) (hy : y.val ∈ B) : (β k y).val ∈ B := by
    have e := h.2 k t ⟨y.val,hin hy⟩
    change β k y = _ at e
    rw [e]
    exact stable k ⟨y.val,hin hy⟩ hy
  refine ⟨fun hx => ?_,step g x⟩
  have e := step g⁻¹ (β g x) hx
  rwa [← StarAlgEquiv.mul_apply,← map_mul,inv_mul_cancel,map_one,StarAlgEquiv.one_apply] at e

theorem invariant (h : Extends τ hm α β) (g : G) (t : ℝ) (x : total τ hm) :
    (β g x).val ∈ W t ↔ x.val ∈ W t :=
  subInvariant τ hm α h t le_rfl (fun k a _ => (α t k a).property) g x

end
end Microstates.FiltrationAction
