import Microstates.Regular

/-! The fixed-space projection and its canonical trace in Lemma 5.4. -/
namespace Microstates.FixedAverage
open Complementation
noncomputable section
variable {G : Type*} [Group G] (D : Subgroup G) [Fintype D]
local notation "Op" => (GroupHilbert G →L[ℂ] GroupHilbert G)

def avg : Op := (Fintype.card D : ℂ)⁻¹ • ∑ d : D, leftRegularOperator (d : G)

theorem mem : avg D ∈ groupVonNeumannAlgebra G := by
  apply Submodule.smul_mem (groupVonNeumannAlgebra G).toStarSubalgebra.toSubmodule
  exact Submodule.sum_mem _ fun d _ => leftRegularOperator_mem_groupVonNeumann _

theorem selfadjoint : star (avg D) = avg D := by
  rw [avg,star_smul,star_sum]
  simp only [star_inv₀,star_natCast,ContinuousLinearMap.star_eq_adjoint,
    leftRegularOperator_adjoint]
  congr 1
  exact Fintype.sum_bijective (fun d : D => d⁻¹) inv_involutive.bijective _ _ (fun _ => rfl)

theorem invariant (d : D) : leftRegularOperator (d : G) * avg D = avg D := by
  rw [avg,mul_smul_comm,Finset.mul_sum]
  simp_rw [← leftRegularOperator_mul]
  congr 1
  exact Fintype.sum_bijective (d * ·) (Group.mulLeft_bijective d) _ _ (fun _ => rfl)

theorem fixed (v : GroupHilbert G) :
    avg D v = v ↔ ∀ d : D, leftRegular (d : G) v = v := by
  constructor
  · intro h d
    calc
      _ = leftRegularOperator (d : G) (avg D v) := by rw [h]; rfl
      _ = v := by rw [← ContinuousLinearMap.mul_apply,invariant,h]
  · intro h
    have hn : (Fintype.card D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have e (d : D) : leftRegularOperator (d : G) v = v := h d
    simp only [avg,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,e,
      Finset.sum_const,Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ hn]

theorem idempotent : avg D * avg D = avg D := by
  ext v : 1
  apply (fixed D _).mpr
  intro d
  exact DFunLike.congr_fun (invariant D d) v

theorem trace : groupVectorFunctional (avg D) = (Fintype.card D : ℂ)⁻¹ := by
  classical
  have e (d : D) : groupVectorFunctional (leftRegularOperator (d : G)) =
      if d = 1 then 1 else 0 := by
    rw [groupVectorFunctional]
    change inner ℂ (groupDelta (1 : G)) (leftRegular (d : G) (groupDelta 1)) = _
    rw [leftRegular_delta,mul_one,orthonormal_iff_ite.mp (groupDelta_orthonormal G)]
    simp [eq_comm]
  simp only [avg,← groupVectorFunctionalCLM_apply]
  simp [groupVectorFunctionalCLM_apply,e]

end
end Microstates.FixedAverage
