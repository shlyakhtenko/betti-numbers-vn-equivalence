import Microstates.CutSupport

namespace Microstates.CutTranslate
open CutPolar CutSupport
variable {A I : Type*} [Ring A] [StarRing A] {D u x p P Q : A}

theorem unique (hp : IsStarProjection P) (hq : IsStarProjection Q)
    (h : ∀ a, P*a = a ↔ Q*a = a) : P = Q := by
  have e := (h P).mp hp.isIdempotentElem.eq
  have f := (h Q).mpr hq.isIdempotentElem.eq
  have g : P*Q = P := by
    simpa only [star_mul,hp.isSelfAdjoint.star_eq,hq.isSelfAdjoint.star_eq] using congrArg star e
  exact g.symm.trans f

theorem identify (hp : IsStarProjection p) (h : Supports D u) (k : Supports (D*p) x)
    (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (ker : ∀ a, P*a = a ↔ D*a = 0)
    (inf : ∀ a, Q*a = a ↔ p*a = a ∧ P*a = a) :
    P = 1-star u*u ∧ Q = p-star x*x := by
  have e := unique hP (sourceProj h).one_sub (fun a => (ker a).trans (kernel h a).symm)
  subst P
  exact ⟨rfl,unique hQ (meet hp h k).1 (fun a => (inf a).trans ((meet hp h k).2 a).symm)⟩

theorem translated (hp : IsStarProjection p) (hu : star u*u = 1) :
    IsStarProjection (u*p*star u) := by
  constructor
  · change u*p*star u*(u*p*star u) = _
    rw [← mul_assoc,← mul_assoc,mul_assoc (u*p) (star u),hu,mul_one,mul_assoc u p p,
      hp.isIdempotentElem.eq]
  · rw [IsSelfAdjoint,star_mul,star_mul,star_star,hp.isSelfAdjoint.star_eq,mul_assoc]

theorem annihilate (Y : Finset I) (v b : I → A)
    (hu : ∀ i, star (v i)*v i = 1) (hp : IsStarProjection p)
    (hb : ∀ i, Commute (b i) (v i*p*star (v i)))
    (hd : D = ∑ i ∈ Y, b i*v i) (k : Supports (D*p) x)
    (E : A) (he : IsStarProjection E)
    (hz : ∀ i ∈ Y, v i*p*star (v i)*E = 0) : E*x = 0 := by
  apply k.left
  rw [hd,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro i hi
  let t := v i*p*star (v i)
  have h : E*t = 0 := by
    have h' := congrArg star (hz i hi)
    rw [star_mul,he.isSelfAdjoint.star_eq,(translated hp (hu i)).isSelfAdjoint.star_eq,
      star_zero] at h'
    exact h'
  have f : t*(v i*p) = v i*p := by
    unfold t
    rw [← mul_assoc,mul_assoc (v i*p),hu,mul_one,mul_assoc,hp.isIdempotentElem.eq]
  rw [mul_assoc (b i),← f,← mul_assoc (b i),(hb i).eq,← mul_assoc E,← mul_assoc E,h,
    zero_mul,zero_mul]

end Microstates.CutTranslate
