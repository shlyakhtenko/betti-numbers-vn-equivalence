import Microstates.CutCovariance

namespace Microstates.CornerShift
open CutJet CutCovariance
noncomputable section
variable {A : Type} [CStarAlgebra A] (p : A)

def cut (x : A) := p*x*p

def tail (s : ℕ → A) (n : ℕ) := s n - cut p (s n) + cut p (s (n+1))

theorem idem (h : p*p = p) (x : A) : cut p (cut p x) = cut p x := by
  rw [cut,cut,← mul_assoc,← mul_assoc,h,mul_assoc (p*x),h]

theorem read (h : p*p = p) (s : ℕ → A) (n : ℕ) :
    cut p (tail p s n) = cut p (s (n+1)) := by
  have lin (a b c : A) : cut p (a-b+c) = cut p a - cut p b + cut p c := by
    simp only [cut,mul_add,mul_sub,add_mul,sub_mul]
  rw [tail,lin,idem p h,idem p h,sub_self,zero_add]

theorem adjoint (h : star p = p) {x : A} (hx : star x = x) :
    star (cut p x) = cut p x := by
  simp only [cut,star_mul,h,hx,mul_assoc]

theorem generates (h : p*p = p) (s : ℕ → A) (M : StarSubalgebra ℂ A)
    (hp : p ∈ M) :
    (∀ n, s n ∈ M) ↔ cut p (s 0) ∈ M ∧ ∀ n, tail p s n ∈ M := by
  have m {x : A} (hx : x ∈ M) : cut p x ∈ M :=
    M.mul_mem (M.mul_mem hp hx) hp
  constructor
  · intro hs
    exact ⟨m (hs _),fun n => M.add_mem (M.sub_mem (hs n) (m (hs _))) (m (hs _))⟩
  · rintro ⟨z,t⟩ n
    have e : ∀ k, cut p (s k) ∈ M := by
      rintro (_ | k)
      · exact z
      · rw [← read p h s k]; exact m (t k)
    have eq : s n = tail p s n - cut p (s (n+1)) + cut p (s n) := by
      unfold tail; abel
    rw [eq]
    exact M.add_mem (M.sub_mem (t n) (e _)) (e _)

def outer (d : Cuts A) (n : ℕ) (a b : A) : ℂ :=
  d n (p*a) (b*p)

def route : Cuts A →ₗ[ℂ] Cuts A where
  toFun d n a b := d n a b - outer p d n a b + outer p d (n+1) a b
  map_add' d e := by funext n a b; simp only [outer, Pi.add_apply]; abel
  map_smul' c d := by funext n a b; simp [outer,mul_add,mul_sub]

theorem product (x y : A) (d e : Cuts A) :
    route p (prod x y d e) = prod x y (route p d) (route p e) := by
  funext n a b
  simp only [route, LinearMap.coe_mk, AddHom.coe_mk, outer, prod, mul_assoc]
  abel

end
end Microstates.CornerShift
