import Microstates.EdgeWick

namespace Microstates.EdgeMoments
open CutJet CutCovariance EdgeShift EdgeCuts WickChain EdgeWick
noncomputable section
variable {A : Type} [CStarAlgebra A] {p q : A} {τ : A →ₗ[ℂ] ℂ}
    {B : Set A} {s : ℕ → A} {c : ℂ}

theorem higher (h : Pair p q) (tr : ∀ a b, τ (a*b) = τ (b*a))
    (hp : p ∈ B) (hq : q ∈ B) (L : Law τ B s (scalar τ))
    (cp : c*c*τ p = 1) (cq : c*c*τ q = 1) (k : ℕ) :
    ∀ ⦃x d⦄, Jet B s (scalar τ) x d →
      τ ((p+q)*wick (c • edge p q (s 0)) (k+1)*x) =
        c * test p q d (wick (c • edge p q (s 0)) k) := by
  let t := c • edge p q (s 0)
  have supp : (p+q)*t = t := by
    simp only [t,mul_smul_comm,edge,add_mul,mul_add,← mul_assoc,h.pp,h.qq,h.pq,h.qp,
      zero_add,add_zero]
  have jt : Jet B s (scalar τ) t (c • part p q τ 0) :=
    .smul c (extract p q τ hp hq 0)
  change ∀ ⦃x d⦄, Jet B s (scalar τ) x d →
      τ ((p+q)*wick t (k+1)*x) = c * test p q d (wick t k)
  induction k using Nat.twoStepInduction with
  | zero =>
    intro x d j
    rw [wick,wick,supp]
    unfold t
    rw [smul_mul_assoc,map_smul,smul_eq_mul,evaluate tr hp hq L j]
  | one =>
    intro x d j
    have a := evaluate tr hp hq L (jt.mul j)
    rw [EdgeWick.step (c := c) h tr j,mul_one,mul_one,one_mul] at a
    change τ ((p+q)*(t*t-1)*x) = c * test p q d t
    rw [mul_sub,← mul_assoc,supp,mul_one,sub_mul,map_sub,mul_assoc,add_mul,map_add]
    have ev (y : A) : τ (t*y) = c * τ (edge p q (s 0)*y) := by
      unfold t; rw [smul_mul_assoc,map_smul,smul_eq_mul]
    rw [ev,a]
    change c*(c*(τ p*τ (q*x)+τ q*τ (p*x))+test p q d t) - _ = _
    linear_combination τ (q*x) * cp + τ (p*x) * cq
  | more k a b =>
    intro x d j
    have center (v : A) (hv : v ∈ B) (e : v*(p+q) = v) :
        τ (v*wick t (k+1)) = 0 := by
      have z := a (.base hv)
      rw [tr _ v,← mul_assoc,e] at z
      simpa [test] using z
    have zp := center p hp (by rw [mul_add,h.pp,h.pq,add_zero])
    have zq := center q hq (by rw [mul_add,h.qp,h.qq,zero_add])
    have z := b (jt.mul j)
    rw [EdgeWick.step (c := c) h tr j,zp,zq,zero_mul,zero_mul,add_zero,
        mul_zero,zero_add] at z
    change _ = c * test p q d (wick t (k+1)*t) at z
    rw [HigherWick.comm,recurrence] at z
    have lin : ∀ y z, test p q d (y+z) = test p q d y + test p q d z := by
      intros
      simp only [test,mul_add,(HigherWick.linear j).addL]
      ring
    rw [lin,mul_add] at z
    rw [wick,← HigherWick.comm,mul_sub,sub_mul,map_sub,← mul_assoc (p+q),
      mul_assoc _ t x,z,a j,add_sub_cancel_right]

end
end Microstates.EdgeMoments
