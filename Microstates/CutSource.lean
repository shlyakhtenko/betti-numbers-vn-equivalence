import Microstates.CutTranslate

namespace Microstates.CutSource
open CutSupport CutTranslate CutPolar
variable {A : Type*} [Ring A] [StarRing A] {D u x p F P Q : A}

theorem restrict (h : Supports D u) (hf : IsStarProjection F) (hd : D*F = D) :
    IsStarProjection (F-star u*u) ∧ ∀ a : A, (F-star u*u)*a = a ↔ F*a = a ∧ D*a = 0 := by
  have he := h.right (1-F) (by rw [mul_sub,mul_one,hd,sub_self])
  rw [mul_sub,mul_one,sub_eq_zero] at he
  have hs : F*star u = star u := by
    simpa only [star_mul,hf.isSelfAdjoint.star_eq] using congrArg star he.symm
  have hl : F*(F-star u*u) = F-star u*u := by
    rw [mul_sub,hf.isIdempotentElem.eq,← mul_assoc,hs]
  refine ⟨(sourceProj h).sub_of_mul_eq_left hf (by rw [mul_assoc,← he]),?_⟩
  intro a
  constructor
  · intro ha
    have fa : F*a = a := by rw [← ha,← mul_assoc,hl]
    rw [sub_mul,fa,sub_eq_self] at ha
    exact ⟨fa,by rw [← h.source,mul_assoc,ha,mul_zero]⟩
  · rintro ⟨fa,da⟩
    rw [sub_mul,fa,mul_assoc,h.right a da,mul_zero,sub_zero]

theorem identify (hf : IsStarProjection F) (hd : D*F = D) (hc : Commute F p)
    (hp : IsStarProjection p) (h : Supports D u) (k : Supports (D*p) x)
    (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (ker : ∀ a, P*a = a ↔ F*a = a ∧ D*a = 0)
    (inf : ∀ a, Q*a = a ↔ p*a = a ∧ P*a = a) :
    P = F-star u*u ∧ Q = F*p-star x*x := by
  have a := restrict h hf hd
  have b := restrict k (hf.mul hp hc) (by
    rw [← mul_assoc,mul_assoc D p F,← hc.eq,← mul_assoc D F,hd,mul_assoc,hp.isIdempotentElem.eq])
  refine ⟨unique hP a.1 (fun y => (ker y).trans (a.2 y).symm),unique hQ b.1 ?_⟩
  intro y
  rw [inf,ker,b.2]
  constructor
  · rintro ⟨py,fy,dy⟩
    rw [mul_assoc,py,fy,mul_assoc,py,dy]
    exact ⟨rfl,rfl⟩
  · rintro ⟨eq,dy⟩
    have py : p*y = y := by
      rw [← eq,← mul_assoc,← mul_assoc,← hc.eq,mul_assoc F p p,hp.isIdempotentElem.eq]
    exact ⟨py,by rwa [mul_assoc,py] at eq,by rwa [mul_assoc,py] at dy⟩

end Microstates.CutSource
