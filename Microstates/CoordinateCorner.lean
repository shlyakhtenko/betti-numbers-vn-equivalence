import Microstates.StableFrame
import Microstates.StableCorner

namespace Microstates.CoordinateCorner
open StableAlgebra Stabilization MinimalTrace ContinuousLinearMap
noncomputable section
variable {G : Type*} [Group G]
set_option maxHeartbeats 1200000

def insertBlock : M G →ₗ[ℂ] Stable G where
  toFun := put 0
  map_add' a b := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    exact map_add (inc 0) _ _
  map_smul' c a := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    exact map_smul (inc 0) c _

def extract : Stable G →ₗ[ℂ] M G where
  toFun := entry 0
  map_add' a b := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    exact map_add (adjoint (inc 0)) _ _
  map_smul' c a := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    exact map_smul (adjoint (inc 0)) c _

theorem left (a : M G) : extract (insertBlock a) = a := StableCorner.enter a 0

theorem right (a : Stable G) : insertBlock (extract a) = base G*a*base G := rfl

theorem mul (a b : M G) : insertBlock (a*b) = insertBlock a*insertBlock b := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  change inc 0 (a.val (b.val (adjoint (inc 0) x))) =
    inc 0 (a.val (adjoint (inc 0) (inc 0 (b.val (adjoint (inc 0) x)))))
  rw [cancel]

theorem adj (a : M G) : insertBlock (star a) = star (insertBlock a) := by
  apply Subtype.ext
  change (inc 0).comp ((star a.val).comp (adjoint (inc 0))) =
    star ((inc 0).comp (a.val.comp (adjoint (inc 0))))
  rw [star_eq_adjoint,star_eq_adjoint,adjoint_comp,adjoint_comp,adjoint_adjoint,comp_assoc]

theorem read_adj (a : Stable G) : extract (star a) = star (extract a) := by
  apply Subtype.ext
  change (adjoint (inc 0)).comp ((star a.val).comp (inc 0)) =
    star ((adjoint (inc 0)).comp (a.val.comp (inc 0)))
  rw [star_eq_adjoint,star_eq_adjoint,adjoint_comp,adjoint_comp,adjoint_adjoint,comp_assoc]

theorem support (a : M G) :
    base G*insertBlock a = insertBlock a ∧ insertBlock a*base G = insertBlock a := by
  change insertBlock 1 * _ = _ ∧ _ * insertBlock 1 = _
  rw [← mul,← mul,one_mul,mul_one]
  exact ⟨rfl,rfl⟩

end
end Microstates.CoordinateCorner
