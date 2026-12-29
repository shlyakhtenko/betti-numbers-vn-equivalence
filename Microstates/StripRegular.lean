import Microstates.StripAction
import Microstates.FibreRoute

namespace Microstates.StripRegular
open MeasureTheory CutAction StripProjection StripAction FibreRoute ContinuousLinearMap
open scoped InnerProductSpace
noncomputable section
variable {Ω G : Type*} [MeasurableSpace Ω] [Group G] (a : Data G Ω)
abbrev Hilb := Space G (Lp ℂ 2 a.μ)
local notation "H" => Lp ℂ 2 a.μ
local notation "W" => Hilb a
local notation "Op" => (Hilb a →L[ℂ] Hilb a)
set_option maxHeartbeats 800000

def left (g : G) : Op :=
  route (Equiv.mulLeft g⁻¹) (fun _ => 1) (fun _ _ => le_rfl)

def right (g : G) : Op :=
  route (Equiv.mulRight g) (fun _ => (pull a g⁻¹).toContinuousLinearMap)
    (fun _ x => (pull a g⁻¹).norm_map x |>.le)

theorem left_apply (g : G) (x : W) (k : G) : left a g x k = x (g⁻¹*k) := rfl

theorem right_apply (g : G) (x : W) (k : G) :
    right a g x k = pull a g⁻¹ (x (k*g)) := rfl

theorem left_mul (g h : G) : left a g * left a h = left a (g*h) := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext i
  simp [mul_apply,left_apply,mul_assoc]

theorem left_one : left a 1 = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext i
  simp [left_apply]

theorem left_adj (g : G) : star (left a g) = left a g⁻¹ := by
  unfold left
  rw [FibreRoute.adj _ _ _ (fun _ => (1 : H →L[ℂ] H)) (fun _ _ => le_rfl)
    (fun _ => star_one _)]
  simp

theorem commute (g h : G) : Commute (left a g) (right a h) := by
  rw [Commute,SemiconjBy]
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext i
  simp only [mul_apply,left_apply,right_apply,mul_assoc]

variable {s : Set Ω}

theorem contract (hs : MeasurableSet s) (x : H) : ‖cut a.μ hs x‖ ≤ ‖x‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [apply_ae hs x] with w hw
  rw [hw]
  exact norm_indicator_le_norm_self _ _

def diag (hs : MeasurableSet s) : Op :=
  route (Equiv.refl G) (fun k => cut a.μ (hs.preimage (a.preserves k).measurable))
    (fun _ => contract a _)

theorem coord (hs : MeasurableSet s) (x : W) (k : G) :
    diag a hs x k = cut a.μ (hs.preimage (a.preserves k).measurable) (x k) := rfl

theorem projection (hs : MeasurableSet s) : IsStarProjection (diag a hs) := by
  constructor
  · change diag a hs * diag a hs = _
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    funext k
    rw [mul_apply,coord,coord]
    exact DFunLike.congr_fun (proj (μ := a.μ)
      (hs.preimage (a.preserves k).measurable)).isIdempotentElem.eq (x k)
  · exact FibreRoute.adj _ _ _ _ _ (fun _ => StripProjection.adj _)

theorem central (hs : MeasurableSet s) (g : G) : Commute (diag a hs) (right a g) := by
  rw [Commute,SemiconjBy]
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext k
  rw [mul_apply,mul_apply,coord,right_apply,right_apply,coord,intertwine]
  have h : a.act g⁻¹ ⁻¹' (a.act (k*g) ⁻¹' s) = a.act k ⁻¹' s := by
    ext w
    simp only [Set.mem_preimage,← a.act_mul,mul_inv_cancel_right]
  congr 2
  exact h.symm

theorem inter {t : Set Ω} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    diag a hs * diag a ht = diag a (hs.inter ht) := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext k
  rw [mul_apply,coord,coord]
  exact DFunLike.congr_fun (product (μ := a.μ) (hs.preimage (a.preserves k).measurable)
    (ht.preimage (a.preserves k).measurable)) (x k)

theorem commute_diag {t : Set Ω} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    Commute (diag a hs) (diag a ht) := by
  rw [Commute,SemiconjBy,inter,inter]
  congr 1
  exact Set.inter_comm _ _

theorem translate (hs : MeasurableSet s) (g : G) :
    left a g * diag a hs * star (left a g) =
      diag a (hs.preimage (a.preserves g⁻¹).measurable) := by
  rw [left_adj]
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext k
  rw [mul_apply,mul_apply,left_apply,coord,left_apply,inv_inv,mul_inv_cancel_left,coord]
  congr 2
  ext w
  simp only [Set.mem_preimage,a.act_mul]

theorem subgraph (g : G) :
    left a g * diag a (a.meas 1) * star (left a g) = diag a (a.meas g⁻¹) := by
  rw [translate]
  congr 1
  rw [a.cov,one_mul]

end
end Microstates.StripRegular
