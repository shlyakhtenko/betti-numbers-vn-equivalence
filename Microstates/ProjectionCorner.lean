import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

namespace Microstates.ProjectionCorner
noncomputable section
variable {A : Type} [CStarAlgebra A]

structure Support (A : Type) [CStarAlgebra A] where
  p : A
  idem : p*p = p
  adj : star p = p
  ne : p ≠ 0

variable (s : Support A)

def space : NonUnitalStarSubalgebra ℂ A where
  carrier := {x | s.p*x = x ∧ x*s.p = x}
  zero_mem' := ⟨mul_zero _,zero_mul _⟩
  add_mem' := by
    rintro a b ⟨l,r⟩ ⟨l',r'⟩
    exact ⟨by rw [mul_add,l,l'],by rw [add_mul,r,r']⟩
  mul_mem' := by
    rintro a b ⟨l,r⟩ ⟨l',r'⟩
    exact ⟨by rw [← mul_assoc,l],by rw [mul_assoc,r']⟩
  smul_mem' := by
    rintro c a ⟨l,r⟩
    exact ⟨by rw [mul_smul_comm,l],by rw [smul_mul_assoc,r]⟩
  star_mem' := by
    rintro a ⟨l,r⟩
    exact ⟨by simpa only [star_mul,s.adj] using congrArg star r,
      by simpa only [star_mul,s.adj] using congrArg star l⟩

instance closed : IsClosed (space s : Set A) :=
  (isClosed_eq (continuous_const.mul continuous_id) continuous_id).inter
    (isClosed_eq (continuous_id.mul continuous_const) continuous_id)

instance unit : One (space s) := ⟨⟨s.p,s.idem,s.idem⟩⟩

instance ring : NormedRing (space s) where
  one_mul a := Subtype.ext a.property.1
  mul_one a := Subtype.ext a.property.2
  dist_eq a b := NormedRing.dist_eq a.val b.val
  norm_mul_le a b := norm_mul_le a.val b.val

instance alg : Algebra ℂ (space s) := Algebra.ofModule smul_mul_assoc mul_smul_comm
instance cstar : CStarAlgebra (space s) where
  norm_smul_le c x := norm_smul_le c x.val

theorem one : (1 : space s).val = s.p := rfl

def incl : space s →ₗ[ℂ] A where
  toFun x := x.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def cut (x : A) : space s :=
  ⟨s.p*x*s.p,by rw [← mul_assoc,← mul_assoc,s.idem],by rw [mul_assoc,s.idem]⟩

theorem fixed (x : space s) : cut s (incl s x) = x :=
  Subtype.ext (show s.p*x.val*s.p = x.val by rw [x.property.1,x.property.2])

end
end Microstates.ProjectionCorner
