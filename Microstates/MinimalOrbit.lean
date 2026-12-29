import Microstates.MinimalTrace

namespace Microstates.MinimalOrbit
open Complementation CutColumn MinimalTrace
open scoped InnerProductSpace
noncomputable section
variable {G : Type*} [Group G]

def conjBy (a : M G) (g : G) := unit g * a * unit g⁻¹

theorem fixed (a : M G) (g : G) : τ (conjBy a g) = τ a := by
  rw [conjBy,cyclic,← mul_assoc,CutPair.mul,inv_mul_cancel,
    show unit (1 : G) = 1 from Subtype.ext leftRegularOperator_one, one_mul]

set_option maxHeartbeats 900000 in
theorem gram {a : M G} (sa : star a = a) (g h : G) :
    ⟪atOne (conjBy a g),atOne (conjBy a h)⟫_ℂ = kernel a (g⁻¹*h) := by
  have adj : star (conjBy a g) = conjBy a g := by
    rw [conjBy,star_mul,star_mul,CutPair.inv,CutPair.inv,inv_inv,sa,mul_assoc]
  change ⟪(conjBy a g).val (groupDelta (1:G)),(conjBy a h).val (groupDelta (1:G))⟫_ℂ = _
  rw [← groupVectorFunctional_star_mul]
  change τ (star (conjBy a g) * conjBy a h) = _
  rw [adj,conjBy,conjBy,kernel, mul_assoc (unit g) a, mul_assoc (unit g), cyclic (unit g),
    mul_inv_rev,inv_inv,← CutPair.mul g⁻¹ h,← CutPair.mul h⁻¹ g]
  simp only [mul_assoc]

theorem finite {a : M G} (sa : star a = a) (ne : a ≠ 0) (small : Scalar a) : Finite G :=
  OrbitObstruction.finite (fun g => atOne (conjBy a g)) (groupDelta (1:G))
    (groupDelta_norm _) (nonzero sa ne small) (fixed a) (gram sa) (summable sa ne small)

end
end Microstates.MinimalOrbit
