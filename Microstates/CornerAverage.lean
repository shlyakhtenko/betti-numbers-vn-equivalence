import Microstates.TraceDetect

namespace Microstates.CornerAverage
open Complementation FreeICC StageIdentification
variable {B A : Type*} [Group B] [Fintype B] [Ring A] [StarRing A]

theorem intertwines (u v : B →* unitary A) (x : A) (k : B) :
    (v k).val * (∑ b, (v b).val * x * star (u b).val) =
      (∑ b, (v b).val * x * star (u b).val) * (u k).val := by
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.mulLeft k) _ _ ?_
  intro i
  have m : Equiv.mulLeft k i = k*i := rfl
  have hk : star (u k).val * (u k).val = 1 := (u k).property.1
  simp only [m,map_mul,Submonoid.coe_mul,star_mul,mul_assoc,
    hk,mul_one]

theorem supports (u v : B →* unitary A) (p q y : A)
    (hp : p*p=p) (hq : q*q=q) (hs : star p = p)
    (hc : ∀ b, (u b).val * p = p * (u b).val)
    (hd : ∀ b, (v b).val * q = q * (v b).val) :
    let x := q*y*p
    let r := ∑ b, (v b).val * x * star (u b).val
    q*r = r ∧ r*p = r := by
  intro x r
  unfold r
  constructor
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    simp only [x,← mul_assoc,← hd]
    rw [mul_assoc (v b).val q q,hq]
  · rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    have h := congrArg star (hc b)
    simp only [star_mul,hs] at h
    rw [mul_assoc,← h,← mul_assoc, mul_assoc (v b).val x p]
    simp only [x, mul_assoc,hp]

variable {G : Type*} [Group G]
set_option maxHeartbeats 1800000 in
theorem exists_corner (icc : ∀ g : G, g ≠ 1 → (conjugates g).Infinite)
    (u v : B →* unitary (Alg G)) (p q : Alg G)
    (hp : p * p = p) (hq : q * q = q) (hs : star p = p)
    (hc : ∀ b, (u b).val * p = p * (u b).val)
    (hd : ∀ b, (v b).val * q = q * (v b).val)
    (he : ∀ b, groupVectorFunctional (star ((v b).val * q)).val =
      groupVectorFunctional (star ((u b).val * p)).val)
    (hn : groupVectorFunctional p.val ≠ 0) :
    ∃ r : Alg G, r ≠ 0 ∧ q*r = r ∧ r*p = r ∧ ∀ b, (v b).val*r = r*(u b).val := by
  obtain ⟨g,hg⟩ := TraceDetect.detect icc (fun b => star ((u b).val * p))
    (fun b => star ((v b).val * q)) he 1 (by simpa only [map_one,
      Submonoid.coe_one,one_mul,hs] using hn)
  let x := q * (CanonicalTrace.regular G g).val * p
  have e (b : B) : star (star ((v b).val * q)) * (CanonicalTrace.regular G g).val *
      star ((u b).val * p) = (v b).val * x * star (u b).val := by
    simp only [x,star_star,star_mul,hs,mul_assoc]
  simp_rw [e] at hg
  obtain ⟨hl,hr⟩ := supports u v p q (CanonicalTrace.regular G g).val hp hq hs hc hd
  exact ⟨_,hg,hl,hr,intertwines u v x⟩

end Microstates.CornerAverage
