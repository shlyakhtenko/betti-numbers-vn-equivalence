import Microstates.CutCovariance

namespace Microstates.EdgeShift
open CutJet CutCovariance
noncomputable section
variable {A : Type} [CStarAlgebra A] (p q : A)

structure Pair : Prop where
  pp : p*p = p
  qq : q*q = q
  pq : p*q = 0
  qp : q*p = 0
  adjp : star p = p
  adjq : star q = q

def edge (x : A) := p*x*q + q*x*p

def tail (s : ℕ → A) (n : ℕ) := s n - edge p q (s n) + edge p q (s (n+1))

theorem idem (h : Pair p q) (x : A) : edge p q (edge p q x) = edge p q x := by
  simp only [edge,mul_add,← mul_assoc,h.pp,h.pq,h.qp,h.qq,zero_mul,
    add_zero,zero_add]
  simp only [mul_assoc,h.pp,h.qq]

theorem read (h : Pair p q) (s : ℕ → A) (n : ℕ) :
    edge p q (tail p q s n) = edge p q (s (n+1)) := by
  have lin (a b c : A) : edge p q (a-b+c) = edge p q a - edge p q b + edge p q c := by
    simp only [edge,mul_add,mul_sub,add_mul,sub_mul]
    abel
  rw [tail,lin,idem p q h,idem p q h,sub_self,zero_add]

theorem adjoint (h : Pair p q) {x : A} (hx : star x = x) :
    star (edge p q x) = edge p q x := by
  simp only [edge,star_add,star_mul,h.adjp,h.adjq,hx,mul_assoc]
  exact add_comm _ _

theorem generates (h : Pair p q) (s : ℕ → A) (M : StarSubalgebra ℂ A)
    (hp : p ∈ M) (hq : q ∈ M) :
    (∀ n, s n ∈ M) ↔ edge p q (s 0) ∈ M ∧ ∀ n, tail p q s n ∈ M := by
  have m {x : A} (hx : x ∈ M) : edge p q x ∈ M :=
    M.add_mem (M.mul_mem (M.mul_mem hp hx) hq) (M.mul_mem (M.mul_mem hq hx) hp)
  constructor
  · intro hs
    exact ⟨m (hs _),fun n => M.add_mem (M.sub_mem (hs n) (m (hs _))) (m (hs _))⟩
  · rintro ⟨z,t⟩ n
    have e : ∀ k, edge p q (s k) ∈ M := by
      rintro (_ | k)
      · exact z
      · rw [← read p q h s k]; exact m (t k)
    have eq : s n = tail p q s n - edge p q (s (n+1)) + edge p q (s n) := by
      unfold tail; abel
    rw [eq]
    exact M.add_mem (M.sub_mem (t n) (e _)) (e _)

def outer (d : Cuts A) (n : ℕ) (a b : A) : ℂ :=
  d n (p*a) (b*q) + d n (q*a) (b*p)

def route : Cuts A →ₗ[ℂ] Cuts A where
  toFun d n a b := d n a b - outer p q d n a b + outer p q d (n+1) a b
  map_add' d e := by funext n a b; simp only [outer, Pi.add_apply]; abel
  map_smul' c d := by funext n a b; simp [outer,mul_add,mul_sub]

theorem product (x y : A) (d e : Cuts A) :
    route p q (prod x y d e) = prod x y (route p q d) (route p q e) := by
  funext n a b
  simp only [route, LinearMap.coe_mk, AddHom.coe_mk, outer, prod, mul_assoc]
  abel

end
end Microstates.EdgeShift
