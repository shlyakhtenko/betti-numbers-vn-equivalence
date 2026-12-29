import Microstates.CutSwap
import Microstates.JoinBound

namespace Microstates.CutSandwich
open scoped ComplexOrder
variable {N I : Type*} [CStarAlgebra N] [PartialOrder N] [StarOrderedRing N]
    {p x R : N} (T : N → ℂ) (φ : N →ₚ[ℂ] ℂ)
    (cycle : ∀ a b, T (a * p * b) = φ (b * a))

include cycle in
theorem upper (hx : x*p = x) (hr : x*star x ≤ R) (w : N) :
    φ (star x * (w*p*star w) * x) ≤ φ (star w * R * w) := by
  rw [CutSwap.sandwich T φ cycle x w hx]
  exact φ.monotone (star_left_conjugate_le_conjugate hr w)

include cycle in
theorem bound (Y : Finset I) (u : I → N) (hp : IsStarProjection p)
    (e : ∀ i, IsStarProjection (u i*p*star (u i)))
    (c : ∀ i, Commute p (u i*p*star (u i)))
    (d : ∀ i j, Commute (u i*p*star (u i)) (u j*p*star (u j)))
    (hx : x*p = x) (hr : x*star x ≤ R)
    (support : ∀ E : N, IsStarProjection E →
      (∀ i ∈ Y, u i*p*star (u i)*E = 0) → E*x = 0) :
    φ (star x*x) ≤ φ R + ∑ i ∈ Y, φ (star ((1-p)*u i)*R*((1-p)*u i)) := by
  obtain ⟨E,hE,_,_,hz,hb⟩ := JoinBound.complement _ Y hp e c d
  have h : φ (star x*(1-E)*x) ≤ φ (star x*(p + ∑ i ∈ Y, (1-p)*(u i*p*star (u i)))*x) :=
    φ.monotone (star_left_conjugate_le_conjugate hb x)
  rw [mul_assoc (star x) (1-E),sub_mul,one_mul,support E hE hz,sub_zero,
    mul_add,add_mul,Finset.mul_sum,Finset.sum_mul,map_add,map_sum] at h
  refine h.trans (add_le_add ?_ (Finset.sum_le_sum fun i _ => ?_))
  · simpa using upper T φ cycle hx hr 1
  · have he : (1-p)*u i*p*star ((1-p)*u i) = (1-p)*(u i*p*star (u i)) := by
      rw [star_mul,hp.one_sub.isSelfAdjoint.star_eq,← mul_assoc,
        mul_assoc (1-p) (u i) p,mul_assoc (1-p) (u i*p) (star (u i)),
        mul_assoc, ((Commute.one_left _).sub_left (c i)).symm.eq,
        ← mul_assoc,hp.one_sub.isIdempotentElem.eq]
    simpa only [he] using upper T φ cycle hx hr ((1-p)*u i)

include cycle in
theorem loss (Y : Finset I) (u : I → N) (hp : IsStarProjection p)
    (e : ∀ i, IsStarProjection (u i*p*star (u i)))
    (c : ∀ i, Commute p (u i*p*star (u i)))
    (d : ∀ i j, Commute (u i*p*star (u i)) (u j*p*star (u j)))
    (hx : x*p = x) (hr : x*star x ≤ R)
    (support : ∀ E : N, IsStarProjection E →
      (∀ i ∈ Y, u i*p*star (u i)*E = 0) → E*x = 0)
    (q : I → ℝ) (r : ℝ) (mass : φ R = r)
    (base : ∀ i, φ (star (u i)*R*u i) = r)
    (overlap : ∀ i, T (R*p*u i*p*star (u i)) = (q i : ℂ)*r) :
    (φ (star x*x)).re - r ≤ r * ∑ i ∈ Y, (1-q i) := by
  have h := bound T φ cycle Y u hp e c d hx hr support
  simp only [mass,fun i => CutSwap.cost T φ cycle hp R (u i) (c i) r (q i)
    (base i) (overlap i)] at h
  have hl := (Complex.le_def.mp h).1
  rw [sub_le_iff_le_add',Finset.mul_sum]
  simpa [Complex.re_sum,mul_comm] using hl

end Microstates.CutSandwich
