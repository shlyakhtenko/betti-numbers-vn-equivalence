import Microstates.StripRegular

namespace Microstates.StripMirror
open MeasureTheory CutAction StripProjection StripAction StripRegular FibreRoute ContinuousLinearMap
open scoped InnerProductSpace Classical
noncomputable section
variable {Ω G : Type*} [MeasurableSpace Ω] [Group G] (a : Data G Ω)
local notation "H" => Lp ℂ 2 a.μ
local notation "W" => Hilb a
local notation "Op" => (Hilb a →L[ℂ] Hilb a)
set_option maxHeartbeats 200000

theorem pull_adj (g : G) : star (pull a g).toContinuousLinearMap =
    (pull a g⁻¹).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [star_eq_adjoint,adjoint_inner_left]
  change ⟪x,pull a g y⟫_ℂ = ⟪pull a g⁻¹ x,y⟫_ℂ
  rw [← (pull a g).inner_map_map (pull a g⁻¹ x) y,compose,inv_mul_cancel,identity]

theorem right_adj (g : G) : star (right a g) = right a g⁻¹ := by
  unfold right
  rw [FibreRoute.adj _ _ _ (fun _ => (pull a g⁻¹⁻¹).toContinuousLinearMap)
    (fun _ x => (pull a g⁻¹⁻¹).norm_map x |>.le) (fun _ => pull_adj a _)]
  rfl

variable {s t : Set Ω}

def constCut (hs : MeasurableSet s) : Op :=
  route (Equiv.refl G) (fun _ => cut a.μ hs) (fun _ => contract a hs)

theorem at_coord (hs : MeasurableSet s) (x : W) (k : G) :
    constCut a hs x k = cut a.μ hs (x k) := rfl

theorem adj (hs : MeasurableSet s) : star (constCut a hs) = constCut a hs :=
  FibreRoute.adj _ _ _ _ _ (fun _ => StripProjection.adj hs)

theorem left_const (hs : MeasurableSet s) (g : G) : Commute (left a g) (constCut a hs) := by
  rw [Commute,SemiconjBy]
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext k
  rw [mul_apply,mul_apply,left_apply,at_coord,at_coord,left_apply]

theorem diag_const (hs : MeasurableSet s) (ht : MeasurableSet t) :
    Commute (diag a hs) (constCut a ht) := by
  rw [Commute,SemiconjBy]
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext k
  rw [mul_apply,mul_apply,StripRegular.coord,at_coord,at_coord,StripRegular.coord,
    ← mul_apply,← mul_apply (cut a.μ ht),product,product]
  congr 2
  exact Set.inter_comm _ _

def vac (x : H) : W := lp.single 2 1 x

theorem first (x : H) : vac a x 1 = x := lp.single_apply_self _ _ _

theorem zero (x : H) {k : G} (h : k ≠ 1) : vac a x k = 0 :=
  lp.single_apply_ne _ _ _ h

theorem left_right (b : Exhaustion a) (n : ℕ) (g : G) :
    left a g (vac a (StripVector.vec (b.meas n) (b.finite n))) =
    right a g⁻¹ (vac a (StripVector.vec (b.meas n) (b.finite n))) := by
  apply lp.ext
  funext k
  rw [left_apply,right_apply]
  by_cases e : k = g
  · subst k
    rw [inv_mul_cancel,mul_inv_cancel,first,StripAction.fixed]
  · rw [zero _ _ (mt inv_mul_eq_one.mp (Ne.symm e)),zero _ _ (mt mul_inv_eq_one.mp e),map_zero]

theorem diag_vac (hs : MeasurableSet s) (x : H) :
    diag a hs (vac a x) = vac a (cut a.μ hs x) := by
  apply lp.ext
  funext k
  rw [StripRegular.coord]
  by_cases e : k = 1
  · subst k
    rw [first,first]
    congr 2
    ext w
    simp only [Set.mem_preimage,a.act_one]
  · rw [zero a x e,zero _ _ e,map_zero]

theorem mirror (hs : MeasurableSet s) (x : H) :
    diag a hs (vac a x) = constCut a hs (vac a x) := by
  rw [diag_vac]
  apply lp.ext
  funext k
  rw [at_coord]
  by_cases e : k = 1
  · subst k
    rw [first,first]
  · rw [zero _ _ e,zero _ _ e,map_zero]

end
end Microstates.StripMirror
