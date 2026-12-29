import Microstates.MinimalTrace
import Complementation.Operator.RegularTrace

namespace Microstates.FiniteCorner
open Complementation MinimalTrace CutColumn
noncomputable section
variable (G : Type*) [Group G] [Fintype G]

def avg : M G := ∑ g : G, unit g

theorem fixed (h : G) : avg G * unit h = avg G := by
  rw [avg,Finset.sum_mul]
  simp only [CutPair.mul]
  exact Fintype.sum_bijective (fun g => g*h) (Group.mulRight_bijective h) _ _ (fun _ => rfl)

theorem tr : τ (avg G) = 1 := by
  classical
  have e (g : G) : τ (unit g) = if g = 1 then 1 else 0 := groupVectorFunctional_regular g
  rw [avg,map_sum]
  simp [e]

theorem exists_scalar : ∃ a : M G, star a = a ∧ a ≠ 0 ∧ Scalar a := by
  refine ⟨avg G,?_,?_,?_⟩
  · rw [avg,star_sum]
    simp only [CutPair.inv]
    exact Fintype.sum_bijective (fun g : G => g⁻¹) inv_involutive.bijective _ _ (fun _ => rfl)
  · intro e
    have h := tr G
    rw [e,map_zero] at h
    exact zero_ne_one h
  · intro b
    refine ⟨τ (avg G * b * avg G),?_⟩
    apply Subtype.ext
    apply groupVonNeumann_ext (avg G * b * avg G).property
      (τ (avg G * b * avg G) • avg G).property
    apply lp.ext
    funext g
    rw [← coeff,← coeff,mul_assoc, fixed,smul_mul_assoc,fixed,map_smul,tr,smul_eq_mul,mul_one]

end
end Microstates.FiniteCorner
