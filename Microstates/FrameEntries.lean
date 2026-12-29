import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

namespace Microstates.FrameEntries
variable {A : Type*} [Ring A] [StarRing A] {n : ℕ} (v : Fin n → A)
    {p q : A}

def entry (a : A) (i j : Fin n) := star (v i)*a*v j

theorem corner (hp : star p = p) (h : ∀ i, v i*p = v i) (a : A) (i j : Fin n) :
    p*entry v a i j*p = entry v a i j := by
  have e : p*star (v i) = star (v i) := by simpa only [star_mul,hp] using congrArg star (h i)
  unfold entry
  rw [← mul_assoc,← mul_assoc,e,mul_assoc _ (v j),h]

theorem adj (a : A) (i j : Fin n) : entry v (star a) i j = star (entry v a j i) := by
  simp [entry,star_mul,mul_assoc]

theorem product (h : ∑ i, v i*star (v i) = q) (a b : A) (ha : a*q = a) (i j : Fin n) :
    entry v (a*b) i j = ∑ k, entry v a i k * entry v b k j := by
  calc
    _ = star (v i)*(a*(∑ k, v k*star (v k))*b)*v j := by rw [h,ha,entry]
    _ = _ := by simp only [Finset.mul_sum,Finset.sum_mul,entry,mul_assoc]

theorem recover (h : ∑ i, v i*star (v i) = q) (a : A) (ha : q*a*q = a) :
    ∑ i, ∑ j, v i*entry v a i j*star (v j) = a := by
  calc
    _ = (∑ i, v i*star (v i))*a*(∑ j, v j*star (v j)) := by
      simp only [Finset.sum_mul,Finset.mul_sum,entry,mul_assoc]
      rw [Finset.sum_comm]
    _ = a := by rw [h,ha]

end Microstates.FrameEntries
