import Microstates.CutPair
import Microstates.OrbitObstruction

/-! Summability of the overlap of a scalar corner with its conjugates. -/
namespace Microstates.MinimalTrace
open Complementation CutColumn
open scoped InnerProductSpace
noncomputable section
abbrev M (G : Type*) [Group G] := ↥(groupVonNeumannAlgebra G).toStarSubalgebra
variable {G : Type*} [Group G]

def τ : M G →ₗ[ℂ] ℂ where
  toFun a := groupVectorFunctional a.val
  map_add' a b := groupVectorFunctional_add a.val b.val
  map_smul' c a := groupVectorFunctional_smul c a.val

theorem cyclic (a b : M G) : τ (a*b) = τ (b*a) :=
  groupVectorFunctional_tracial a.property b.property

theorem coeff (a : M G) (g : G) :
    τ (a * unit g⁻¹) = a.val (groupDelta (1 : G)) g := by
  rw [← CutPair.inv]
  exact Coefficients.coefficient_eq a g

def Scalar (a : M G) := ∀ b : M G, ∃ c : ℂ, a*b*a = c • a
def kernel (a : M G) (g : G) := τ (a * unit g * a * unit g⁻¹)

variable {a : M G} (sa : star a = a) (ne : a ≠ 0) (small : Scalar a)

include sa ne small in
theorem nonzero : τ a ≠ 0 := by
  obtain ⟨c,h⟩ := small 1
  rw [mul_one] at h
  intro z
  apply ne
  have e : τ (star a * a) = 0 := by rw [sa,h,map_smul,z,smul_zero]
  exact Subtype.ext ((groupVectorFunctional_square_eq_zero_iff a.property).mp e)

include sa ne small in
theorem summable : Summable (kernel a) := by
  obtain ⟨b,hb⟩ := small 1
  rw [mul_one] at hb
  have hn := nonzero sa ne small
  refine ((groupVectorFunctional_mul_summable a.property a.val).mul_left (b / τ a)).congr ?_
  intro g
  rw [← coeff, ← coeff, inv_inv]
  obtain ⟨c,hc⟩ := small (unit g)
  have e : c * τ a = b * τ (a * unit g) := by
    calc
      _ = τ (a * unit g * a) := by rw [hc,map_smul]; rfl
      _ = τ (a * a * unit g) := by rw [cyclic (a * unit g), mul_assoc]
      _ = _ := by rw [hb,smul_mul_assoc,map_smul]; rfl
  rw [kernel,hc,smul_mul_assoc,map_smul,smul_eq_mul,← mul_assoc]
  congr 1
  rw [div_mul_eq_mul_div, div_eq_iff hn, e]

end
end Microstates.MinimalTrace
