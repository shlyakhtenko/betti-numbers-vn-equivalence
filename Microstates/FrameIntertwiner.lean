import Microstates.FrameRange

namespace Microstates.FrameIntertwiner
open CornerChart FrameCoding
variable {A B C : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [Ring B] [StarRing B] [Algebra ℂ B] [Ring C] [StarRing C] [Algebra ℂ C]
    {p q : A} (D : Chart B A p) (E : Chart C A q) {n k : ℕ}
    (v : Fin n → A) (u : Fin k → A)
    (vp : ∀ i, v i*p = v i) (vs : ∑ i, v i*star (v i) = q)
    (up : ∀ a, p*u a = u a) (uq : ∀ a, u a*q = u a) (us : ∑ a, u a*star (u a) = p)

def column (a : Fin k) (i : Fin n) := D.read (star (v i) * star (u a))

include vp up in
theorem entry (a : Fin k) (i : Fin n) :
    D.inc (column D v u a i) = star (v i)*star (u a) := by
  have h₁ : p*star (v i) = star (v i) := by
    simpa only [star_mul,symm D] using congrArg star (vp i)
  have h₂ : star (u a)*p = star (u a) := by
    simpa only [star_mul,symm D] using congrArg star (up a)
  rw [column,D.right,← mul_assoc p,h₁,mul_assoc,h₂]

include vp vs up uq us in
theorem gram : ∑ a, ∑ i, star (column D v u a i)*column D v u a i = 1 := by
  apply faithful D
  simp only [map_sum,D.mul,D.adj,entry D v u vp up,star_mul,star_star,D.unit]
  refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) us
  have h := congrArg (fun x => u a * x * star (u a)) vs
  simpa only [Finset.mul_sum,Finset.sum_mul,uq,mul_assoc] using h

include vp vs up in
theorem apply_column (x : C) (a : Fin k) (i : Fin n) :
    D.inc (∑ j, forward D E v x i j * column D v u a j) =
      star (v i)*E.inc x*star (u a) := by
  simp only [map_sum,D.mul,entry D v u vp up,at_entry D E v vp,FrameEntries.entry]
  have h := congrArg (fun z => (star (v i)*E.inc x)*z*star (u a)) vs
  simp only [Finset.mul_sum,Finset.sum_mul] at h
  rw [mul_assoc _ (E.inc x) q,(support E x).2] at h
  simpa only [mul_assoc] using h

include vp vs up uq in
theorem supported (a : Fin k) (i : Fin n) :
    ∑ j, forward D E v 1 i j * column D v u a j = column D v u a i := by
  have h : q * star (u a) = star (u a) := by
    simpa only [star_mul,symm E] using congrArg star (uq a)
  apply faithful D
  rw [apply_column D E v u vp vs up,E.unit,mul_assoc,h,entry D v u vp up]

include vp vs up uq us in
theorem intertwine (x : B) (a : Fin k) (i : Fin n) :
    ∑ b, ∑ j, forward D E v (forward E D u x a b) i j * column D v u b j =
      column D v u a i * x := by
  apply faithful D
  rw [map_sum,D.mul,entry D v u vp up]
  simp only [apply_column D E v u vp vs up,at_entry E D u uq,FrameEntries.entry]
  have h := congrArg (fun z => star (v i)*star (u a)*(D.inc x*z)) us
  simpa only [Finset.mul_sum,Finset.sum_mul,(support D x).2,mul_assoc] using h

end Microstates.FrameIntertwiner
