import Microstates.LocalDensity
import Microstates.RightCommutant

/-! The square operator EE* for Lemma 5.10. -/
namespace Microstates.LocalGram
open Complementation LocalWords LocalDensity SemidirectProduct InfiniteShift
open scoped InnerProductSpace
noncomputable section
local notation "W" => GroupHilbert G
local notation "u" => (inr σ : G)
local notation "r" => (x*b)

def P : W →L[ℂ] W := (2 : ℂ)⁻¹ • (1 + leftRegularOperator u)
def B : W →L[ℂ] W := P + leftRegularOperator r * P * leftRegularOperator r⁻¹

theorem apply_P (v : W) : P v = average v := rfl
theorem apply_B (v : W) : B v = row (v,leftRegular r⁻¹ v) := rfl

theorem mem : B ∈ groupVonNeumannAlgebra G := by
  let M := (groupVonNeumannAlgebra G).toStarSubalgebra
  have hp : P ∈ M := M.smul_mem (M.add_mem M.one_mem
    (leftRegularOperator_mem_groupVonNeumann u)) _
  exact M.add_mem hp (M.mul_mem (M.mul_mem (leftRegularOperator_mem_groupVonNeumann r) hp)
    (leftRegularOperator_mem_groupVonNeumann r⁻¹))

theorem selfadjoint : star B = B := by
  have hp : star P = P := by
    have e : u⁻¹ = u := by rw [← map_inv,show σ⁻¹ = σ from Equiv.symm_swap _ _]
    simp only [P,star_smul,star_inv₀,star_ofNat,star_add,star_one,
      ContinuousLinearMap.star_eq_adjoint,leftRegularOperator_adjoint,e]
  rw [B,star_add,hp,star_mul,star_mul,hp,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.star_eq_adjoint,leftRegularOperator_adjoint,leftRegularOperator_adjoint,
    inv_inv,mul_assoc]

theorem inner_P (v : W) : ⟪P v,v⟫_ℂ = ⟪P v,P v⟫_ℂ := by
  have e := invariant v σ (show σ 0 = 0 by decide)
  have he : u⁻¹ = u := by rw [← map_inv,show σ⁻¹ = σ from Equiv.symm_swap _ _]
  have h : ⟪P v,leftRegular u v⟫_ℂ = ⟪P v,v⟫_ℂ := by
    rw [← he,← slide,apply_P,e]
  conv_rhs => rhs; rw [apply_P,average]
  rw [inner_smul_right,inner_add_right,h,← two_mul,inv_mul_cancel_left₀ (by norm_num)]

theorem injective : Function.Injective B := by
  apply (injective_iff_map_eq_zero B).mpr
  intro v hv
  have h := congrArg (fun z => (⟪z,v⟫_ℂ).re) hv
  change (⟪P v + leftRegular r (P (leftRegular r⁻¹ v)),v⟫_ℂ).re = (⟪(0 : W),v⟫_ℂ).re at h
  have normsq (z : W) : (⟪z,z⟫_ℂ).re = ‖z‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) z).symm
  rw [inner_add_left,slide,inner_P,inner_P,inner_zero_left,Complex.add_re,
    normsq,normsq,Complex.zero_re] at h
  have hp : P v = 0 := by
    apply norm_eq_zero.mp
    nlinarith
  have hq : P (leftRegular r⁻¹ v) = 0 := by
    apply norm_eq_zero.mp
    nlinarith
  have neg (z : W) (hz : P z = 0) : leftRegular u z = -z := by
    rw [apply_P,average,smul_eq_zero] at hz
    exact eq_neg_of_add_eq_zero_right (hz.resolve_left (by norm_num))
  apply fixed infinite
  rw [shift,leftRegular_mul,leftRegular_mul,leftRegular_mul,neg _ hq,map_neg,← leftRegular_mul,
    mul_inv_cancel,leftRegular_one,map_neg,neg _ hp,neg_neg]

end
end Microstates.LocalGram
