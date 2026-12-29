import Microstates.EdgeFamily

namespace Microstates.EdgeWick
open CutJet CutCovariance EdgeShift EdgeCuts WickChain
noncomputable section
variable {A : Type} [CStarAlgebra A] {p q : A} {τ : A →ₗ[ℂ] ℂ}
    {B : Set A} {s : ℕ → A} {c : ℂ}

def test (p q : A) (d : Cuts A) (y : A) := d 0 (p*y) q + d 0 (q*y) p

theorem evaluate (tr : ∀ a b, τ (a*b) = τ (b*a)) (hp : p ∈ B) (hq : q ∈ B)
    (L : Law τ B s (scalar τ)) {x d} (j : Jet B s (scalar τ) x d) :
    τ (edge p q (s 0)*x) = test p q d 1 := by
  rw [edge,add_mul,map_add,test,mul_one,mul_one]
  rw [mul_assoc,mul_assoc,tr p,← mul_assoc (s 0),mul_assoc (s 0),mul_assoc (s 0),
    L (cross q p τ j hq hp),mul_assoc q,mul_assoc,tr q,
    mul_assoc (s 0),mul_assoc (s 0),L (cross p q τ j hp hq),
    one_mul,mul_one,one_mul,mul_one,add_comm]

theorem contract (h : Pair p q) (tr : ∀ a b, τ (a*b) = τ (b*a)) (x y : A) :
    test p q (prod (c • edge p q (s 0)) x (c • part p q τ 0) 0) y =
      c * (τ (p*y)*τ (q*x) + τ (q*y)*τ (p*x)) := by
  have cyc (u v w : A) : τ (u*v*w) = τ (w*u*v) := by rw [tr _ w,← mul_assoc]
  simp only [test,prod,Pi.zero_apply,add_zero,Pi.smul_apply,smul_eq_mul,part,if_true]
  rw [cyc p y p,cyc p y q,cyc q y p,cyc q y q]
  simp only [← mul_assoc,h.pp,h.qq,h.qp,h.pq,zero_mul,map_zero,add_zero,zero_add]
  rw [cyc q x q,cyc p x p,h.pp,h.qq]
  ring

theorem step (h : Pair p q) (tr : ∀ a b, τ (a*b) = τ (b*a))
    {x d} (_j : Jet B s (scalar τ) x d) (y : A) :
    test p q (prod (c • edge p q (s 0)) x (c • part p q τ 0) d) y =
      c * (τ (p*y)*τ (q*x) + τ (q*y)*τ (p*x)) +
      test p q d (y*(c • edge p q (s 0))) := by
  rw [← contract (s := s) h tr]
  simp only [test,prod,Pi.zero_apply,add_zero,mul_assoc]
  abel

end
end Microstates.EdgeWick
