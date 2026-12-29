import Microstates.ActionLaw

namespace Microstates.UnionAction
open CStarAbsorption ActionLaw
open scoped ComplexOrder
noncomputable section
variable {A G : Type} [CStarAlgebra A] [Group G]
    {W : ℝ → StarSubalgebra ℂ A} (hm : Monotone W)

def stages (hm : Monotone W) : StarSubalgebra ℂ A where
  carrier := {x | ∃ t : ℝ, x ∈ W t}
  algebraMap_mem' c := ⟨0,(W 0).algebraMap_mem c⟩
  add_mem' := by
    rintro a b ⟨s,hs⟩ ⟨t,ht⟩
    exact ⟨max s t,add_mem (hm (le_max_left _ _) hs) (hm (le_max_right _ _) ht)⟩
  mul_mem' := by
    rintro a b ⟨s,hs⟩ ⟨t,ht⟩
    exact ⟨max s t,mul_mem (hm (le_max_left _ _) hs) (hm (le_max_right _ _) ht)⟩
  star_mem' := by
    rintro a ⟨s,hs⟩
    exact ⟨s,star_mem hs⟩

def inc (t : ℝ) : W t →⋆ₐ[ℂ] stages hm :=
  (W t).subtype.codRestrict (stages hm) (fun x => ⟨t,x.property⟩)

theorem cover (x : stages hm) : ∃ t : ℝ, ∃ a : W t, inc hm t a = x := by
  obtain ⟨t,h⟩ := x.property
  exact ⟨t,⟨x.val,h⟩,rfl⟩

theorem common (x y : stages hm) :
    ∃ t : ℝ, ∃ a b : W t, inc hm t a = x ∧ inc hm t b = y := by
  obtain ⟨s,h⟩ := x.property
  obtain ⟨t,k⟩ := y.property
  exact ⟨max s t,⟨x.val,hm (le_max_left _ _) h⟩,⟨y.val,hm (le_max_right _ _) k⟩,rfl,rfl⟩

variable (α : ∀ t, Actions G (W t))

def Compatible := ∀ (s t : ℝ) (h : s ≤ t) (g : G) (x : W s),
    (α t g ⟨x.val,hm h x.property⟩).val = (α s g x).val

def applyAt (g : G) (x : stages hm) : stages hm :=
  inc hm (cover hm x).choose (α _ g (cover hm x).choose_spec.choose)

variable (hc : Compatible hm α)
include hc

theorem agrees (g : G) (t : ℝ) (a : W t) :
    applyAt hm α g (inc hm t a) = inc hm t (α t g a) := by
  let x := inc hm t a
  let s := (cover hm x).choose
  let b : W s := (cover hm x).choose_spec.choose
  have he : b.val = a.val := congrArg Subtype.val (cover hm x).choose_spec.choose_spec
  apply Subtype.ext
  change (α s g b).val = (α t g a).val
  rcases le_total s t with h|h
  · rw [← hc s t h g b]
    exact congrArg (fun v : W t => (α t g v).val) (Subtype.ext he)
  rw [← hc t s h g a]
  exact congrArg (fun v : W s => (α s g v).val) (Subtype.ext he)

theorem identity (x : stages hm) : applyAt hm α 1 x = x := by
  obtain ⟨t,a,rfl⟩ := cover hm x
  rw [agrees hm α hc,map_one,StarAlgEquiv.one_apply]

theorem compose (g h : G) (x : stages hm) :
    applyAt hm α (g*h) x = applyAt hm α g (applyAt hm α h x) := by
  obtain ⟨t,a,rfl⟩ := cover hm x
  rw [agrees hm α hc,agrees hm α hc,agrees hm α hc,map_mul,StarAlgEquiv.mul_apply]

def equiv (hc : Compatible hm α) (g : G) : stages hm ≃⋆ₐ[ℂ] stages hm where
  toFun := applyAt hm α g
  invFun := applyAt hm α g⁻¹
  left_inv x := by rw [← compose hm α hc,inv_mul_cancel,identity hm α hc]
  right_inv x := by rw [← compose hm α hc,mul_inv_cancel,identity hm α hc]
  map_mul' x y := by
    obtain ⟨t,a,b,rfl,rfl⟩ := common hm x y
    rw [← map_mul,agrees hm α hc,agrees hm α hc,agrees hm α hc,map_mul,map_mul]
  map_add' x y := by
    obtain ⟨t,a,b,rfl,rfl⟩ := common hm x y
    rw [← map_add,agrees hm α hc,agrees hm α hc,agrees hm α hc,map_add,map_add]
  map_smul' r x := by
    obtain ⟨t,a,rfl⟩ := cover hm x
    rw [← map_smul,agrees hm α hc,agrees hm α hc,map_smul,map_smul]
  map_star' x := by
    obtain ⟨t,a,rfl⟩ := cover hm x
    rw [← map_star,agrees hm α hc,agrees hm α hc,map_star,map_star]

def action (hc : Compatible hm α) : Actions G (stages hm) where
  toFun := equiv hm α hc
  map_one' := StarAlgEquiv.ext (identity hm α hc)
  map_mul' g h := StarAlgEquiv.ext (compose hm α hc g h)

theorem trace [PartialOrder A] [StarOrderedRing A] (τ : FaithfulTracialState A)
    (tr : ∀ (t : ℝ) (g : G) (x : W t), τ.positiveMap (α t g x).val = τ.positiveMap x.val)
    (g : G) (x : stages hm) :
    τ.positiveMap (action hm α hc g x).val = τ.positiveMap x.val := by
  obtain ⟨t,a,rfl⟩ := cover hm x
  change τ.positiveMap (applyAt hm α g (inc hm t a)).val = _
  rw [agrees hm α hc]
  exact tr t g a

end
end Microstates.UnionAction
