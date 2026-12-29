import Microstates.InfiniteShift
import Complementation.Operator.RegularAdjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

namespace Microstates.LocalDensity
open Complementation LocalWords InfiniteShift SemidirectProduct
open scoped InnerProductSpace
noncomputable section
local notation "W" => GroupHilbert G
local notation "u" => (inr σ : G)
local notation "r" => (x*b)

theorem slide (g : G) (v z : W) :
    ⟪leftRegular g z,v⟫_ℂ = ⟪z,leftRegular g⁻¹ v⟫_ℂ := by
  change ⟪leftRegularOperator g z,v⟫_ℂ = _
  rw [← ContinuousLinearMap.adjoint_inner_right (leftRegularOperator g) z v,
    leftRegularOperator_adjoint]
  rfl

theorem negative (v : W) (h : ∀ z, ⟪average z,v⟫_ℂ = 0) :
    leftRegular u v = -v := by
  have hi : u⁻¹ = u := by rw [← map_inv,show σ⁻¹ = σ from Equiv.symm_swap _ _]
  have e (z : W) : ⟪z,v + leftRegular u v⟫_ℂ = 0 := by
    have he := h z
    rw [average,inner_smul_left,inner_add_left,slide,hi] at he
    rw [inner_add_right]
    exact (mul_eq_zero.mp he).resolve_left (by simp)
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact inner_self_eq_zero.mp (e _))

def row : (W × W) →ₗ[ℂ] W where
  toFun p := average p.1 + leftRegular r (average p.2)
  map_add' := by
    intro p q
    simp only [Prod.fst_add,Prod.snd_add,average,map_add,smul_add]
    abel
  map_smul' := by
    intro c p
    simp only [Prod.smul_fst,Prod.smul_snd,average,map_add,map_smul,RingHom.id_apply,smul_add]
    simp only [smul_comm (2:ℂ)⁻¹ c]

theorem dense : (LinearMap.range row).topologicalClosure = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff,Submodule.orthogonal_closure]
  apply eq_bot_iff.mpr
  intro v hv
  have h (p : W × W) : ⟪row p,v⟫_ℂ = 0 := hv _ ⟨p,rfl⟩
  have e := negative v (fun z => by simpa [row,average] using h (z,0))
  have d := negative (leftRegular r⁻¹ v) (fun z => by
    rw [← slide]
    simpa [row,average] using h (0,z))
  apply (show leftRegular shift v = v → v ∈ (⊥ : Submodule ℂ W) from
    fun he => fixed infinite v he)
  rw [shift,leftRegular_mul,leftRegular_mul,leftRegular_mul,d,map_neg,← leftRegular_mul,
    mul_inv_cancel,leftRegular_one,map_neg,e,neg_neg]

end
end Microstates.LocalDensity
