import Mathlib.Analysis.CStarAlgebra.Classes

/-! Extend a group representation supported on a projection by the
identity on the complementary projection. -/
namespace Microstates.CornerRepresentation
noncomputable section
variable {A G : Type} [CStarAlgebra A] [Group G]

structure Rep (p : A) where
  val : G → A
  one : val 1 = p
  mul : ∀ x y, val (x*y) = val x * val y
  adj : ∀ x, star (val x) = val x⁻¹

variable {p : A} (r : Rep (G := G) p)

theorem left (x : G) : p * r.val x = r.val x := by
  simpa only [r.one,one_mul] using (r.mul 1 x).symm

theorem right (x : G) : r.val x * p = r.val x := by
  simpa only [r.one,mul_one] using (r.mul x 1).symm

include r in
theorem idem : p*p = p := by
  rw [← r.one,← r.mul,one_mul]

include r in
theorem adjoint : star p = p := by rw [← r.one,r.adj,inv_one]

def full (x : G) := r.val x + (1-p)

theorem identity : full r 1 = 1 := by rw [full,r.one]; abel

theorem product (x y : G) : full r (x*y) = full r x * full r y := by
  rw [full,full,full,r.mul,add_mul,mul_add,mul_sub,mul_one,right,sub_self,add_zero,
    mul_add (1-p),sub_mul,one_mul,left,sub_self,zero_add,
    sub_mul,one_mul,mul_sub,mul_one,idem r,sub_self,sub_zero]

theorem star_full (x : G) : star (full r x) = full r x⁻¹ := by
  rw [full,star_add,star_sub,star_one,adjoint r,r.adj,full]

def extend : G →* unitary A where
  toFun x := ⟨full r x,by
    constructor
    · rw [star_full,← product,inv_mul_cancel,identity]
    · rw [star_full,← product,mul_inv_cancel,identity]⟩
  map_one' := Subtype.ext (identity r)
  map_mul' x y := Subtype.ext (product r x y)

theorem cut (x : G) : (extend r x).val * p = r.val x := by
  change (r.val x + (1-p))*p = _
  rw [add_mul,right,sub_mul,one_mul,idem r,sub_self,add_zero]

theorem commute (x : G) : p * (extend r x).val = (extend r x).val * p := by
  rw [cut]
  change p*(r.val x + (1-p)) = _
  rw [mul_add,left,mul_sub,mul_one,idem r,sub_self,add_zero]

end
end Microstates.CornerRepresentation
