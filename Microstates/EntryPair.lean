import Microstates.CornerFrame

namespace Microstates.EntryPair
open ProjectionCorner
noncomputable section

def a : ℂ := (1 + Complex.I) / 2
def b : ℂ := (1 - Complex.I) / 2

theorem adj : star a = b := by simp [a,b,sub_eq_add_neg]

theorem diag : a*b+b*a = 1 := by
  unfold a b
  linear_combination (-1/2 : ℂ) * Complex.I_sq

theorem off : a*a+b*b = 0 := by
  unfold a b
  linear_combination (1/2 : ℂ) * Complex.I_sq

variable {A I : Type} [CStarAlgebra A]

def mix (x y : A) := a • x + b • y

theorem self {x y : A} (e : star x = y) : star (mix x y) = mix x y := by
  subst y
  have h : star b = a := by rw [← adj,star_star]
  simp only [mix,star_add,star_smul,adj,h,star_star,add_comm]

theorem recover (x y : A) : b • mix x y + a • mix y x = x := by
  unfold mix
  rw [smul_add,smul_add,smul_smul,smul_smul,smul_smul,smul_smul,add_comm
    ((b*a) • x),add_add_add_comm,← add_smul,← add_smul,add_comm (b*b),off,
    add_comm (b*a),diag,zero_smul,one_smul,zero_add]

structure Units (s : Support A) (B : StarSubalgebra ℂ A) (u : I → A) : Prop where
  mem : ∀ i, u i ∈ B
  supp : ∀ i, s.p * u i = u i
  same : ∀ i, u i * star (u i) = s.p
  diff : ∀ i j, i ≠ j → u i * star (u j) = 0

variable {s : Support A} {B : StarSubalgebra ℂ A} {u : I → A} (h : Units s B u)

def entry (h : Units s B u) (i j : I) (x : A) : space s :=
  ⟨u i*x*star (u j),by rw [← mul_assoc,← mul_assoc,h.supp],
    by rw [mul_assoc,← s.adj,← star_mul,h.supp]⟩

theorem entry_star (i j : I) (x : A) (sa : star x = x) :
    star (entry h i j x) = entry h j i x := by
  apply Subtype.ext
  change star (u i*x*star (u j)) = u j*x*star (u i)
  rw [star_mul,star_star,star_mul,sa,mul_assoc]

end
end Microstates.EntryPair
