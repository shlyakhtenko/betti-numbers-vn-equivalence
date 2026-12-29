import Microstates.StableAlgebra
import Microstates.CornerMass
import CStarAbsorption.VonNeumannStarOrder

namespace Microstates.StableMass
open StableAlgebra Stabilization MinimalTrace Complementation ContinuousLinearMap
open scoped InnerProductSpace
noncomputable section
variable {G : Type*} [Group G]
set_option maxHeartbeats 1400000

theorem square (a : Stable G) :
    (τ (entry 0 (a * star a))).re = ‖adjoint a.val (inc 0 (groupDelta (1 : G)))‖ ^ 2 := by
  let x := groupDelta (1 : G)
  change (⟪x,adjoint (inc 0) (a.val (adjoint a.val (inc 0 x)))⟫_ℂ).re = _
  rw [adjoint_inner_right,← adjoint_inner_left]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

theorem faithful (a : Stable G) (ha : base G*a = a) (hn : a ≠ 0) :
    0 < (τ (entry 0 (a*star a))).re := by
  rw [square]
  apply sq_pos_of_ne_zero
  apply norm_ne_zero_iff.mpr
  intro hz
  let b := entry 0 (a*star a)
  have e : b.val = 0 := by
    apply (groupVectorFunctional_square_eq_zero_iff b.property).mp
    rw [groupVectorFunctional_star_mul]
    have h : b.val (groupDelta (1 : G)) = 0 := by
      change adjoint (inc 0) (a.val (adjoint a.val (inc 0 (groupDelta (1 : G))))) = 0
      rw [hz,map_zero,map_zero]
    rw [h,inner_zero_right]
  have hs : star a*base G = star a := by simpa only [star_mul,adj] using congrArg star ha
  have he : a.val * star a.val = 0 := by
    have h : a*star a = base G*(a*star a)*base G := by rw [← mul_assoc,ha,mul_assoc,hs]
    change (a*star a).val = _
    rw [h]
    apply ContinuousLinearMap.ext
    intro x
    change inc 0 (b.val (adjoint (inc 0) x)) = 0
    rw [e,zero_apply,map_zero]
  have h := (CStarRing.norm_self_mul_star (x := a.val)).symm.trans ((congrArg norm he).trans norm_zero)
  exact hn (Subtype.ext (norm_eq_zero.mp (mul_self_eq_zero.mp h)))

theorem product (a b : Stable G) (h : a*base G = a) :
    entry 0 (a*b) = entry 0 a * entry 0 b := by
  calc
    _ = entry 0 (a*base G*b) := by rw [h]
    _ = _ := rfl

local instance (D : Type*) [Group D] : IsClosed (Stabilization.algebra D : Set (Stabilization.Op D)) :=
  CStarAbsorption.vonNeumann_norm_isClosed (ambient D)

def trace (G : Type*) [Group G] : CornerMass.Trace (base G) where
  mass a := (τ (entry 0 a)).re
  pos := faithful
  cycle a hl hr := by
    have h : star a*base G = star a := by simpa only [star_mul,adj] using congrArg star hl
    rw [product _ _ hr,product _ _ h,cyclic]
  add a b := by
    have h : entry 0 (a+b) = entry 0 a + entry 0 b := by
      apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro x
      exact map_add (adjoint (inc 0)) _ _
    rw [h,map_add,Complex.add_re]

end
end Microstates.StableMass
