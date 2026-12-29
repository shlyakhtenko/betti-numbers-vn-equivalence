import Microstates.CutPolar

namespace Microstates.CutSupport
open CutPolar
variable {A : Type*} [Ring A] [StarRing A] {D u x p : A}

theorem rangeProj (h : Supports D u) : IsStarProjection (u*star u) := by
  constructor
  · change u*star u*(u*star u) = _
    rw [← mul_assoc,h.partial_iso]
  · simp [IsSelfAdjoint]

theorem sourceProj (h : Supports D u) : IsStarProjection (star u*u) := by
  constructor
  · change star u*u*(star u*u) = _
    rw [mul_assoc,← mul_assoc u,h.partial_iso]
  · simp [IsSelfAdjoint]

theorem kernel (h : Supports D u) (a : A) :
    (1-star u*u)*a = a ↔ D*a = 0 := by
  rw [sub_mul,one_mul,sub_eq_self]
  constructor
  · intro he
    rw [← h.source,mul_assoc,he,mul_zero]
  · intro he
    rw [mul_assoc,h.right a he,mul_zero]

theorem cut (hp : IsStarProjection p) (k : Supports (D*p) x) : x*p = x := by
  have e := k.right (1-p) (by rw [mul_assoc,hp.mul_one_sub_self,mul_zero])
  rw [mul_sub,mul_one] at e
  exact (sub_eq_zero.mp e).symm

theorem meet (hp : IsStarProjection p) (h : Supports D u) (k : Supports (D*p) x) :
    IsStarProjection (p-star x*x) ∧ ∀ a : A, (p-star x*x)*a = a ↔
      p*a = a ∧ (1-star u*u)*a = a := by
  have he := cut hp k
  have hl : p*star x = star x := by
    simpa only [star_mul,hp.isSelfAdjoint.star_eq] using congrArg star he
  have hs : p*(p-star x*x) = p-star x*x := by
    rw [mul_sub,hp.isIdempotentElem.eq,← mul_assoc,hl]
  refine ⟨(sourceProj k).sub_of_mul_eq_left hp (by rw [mul_assoc,he]),?_⟩
  intro a
  rw [kernel h]
  constructor
  · intro ha
    have pa : p*a = a := by rw [← ha,← mul_assoc,hs]
    refine ⟨pa,?_⟩
    rw [sub_mul,pa,sub_eq_self] at ha
    rw [← pa,← mul_assoc,← k.source,mul_assoc,ha,mul_zero]
  · rintro ⟨pa,da⟩
    rw [sub_mul,pa,mul_assoc,k.right a (by rw [mul_assoc,pa,da]),mul_zero,sub_zero]

theorem below [PartialOrder A] [StarOrderedRing A] (h : Supports D u)
    (k : Supports (D*p) x) : x*star x ≤ u*star u := by
  have e := k.left (1-u*star u) (by rw [← mul_assoc,sub_mul,one_mul,h.target,sub_self,zero_mul])
  rw [sub_mul,one_mul,sub_eq_zero] at e
  exact sub_nonneg.mp ((rangeProj k).sub_of_mul_eq_right (rangeProj h)
    (by rw [← mul_assoc,← e])).nonneg

end Microstates.CutSupport
