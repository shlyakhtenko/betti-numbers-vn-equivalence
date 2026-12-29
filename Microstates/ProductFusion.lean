import Microstates.SplitRefinement
import Microstates.TraceSequence

namespace Microstates.ProductFusion
open CStarAbsorption NormedSpace SplitRefinement TraceSequence
open scoped ComplexOrder
noncomputable section
variable {A : Type} [CStarAlgebra A]

def left (x : ℕ → A) (i : ℕ) := product (fun j => exp (x j)) i

def turned (x y : ℕ → A) (i : ℕ) := star (left x i) * y i * left x i

theorem conjugate {a : A} (ha : a ∈ unitary A) (b : A) :
    exp (star a * b * a) = star a * exp b * a := by
  let u : unitary A := ⟨a,ha⟩
  let e := Unitary.conjStarAlgAut ℂ A u⁻¹
  have he (z : A) : e z = star a * z * a := by
    change star a * z * star (star a) = _
    rw [star_star]
  rw [← he,← he]
  exact (map_exp_of_mem_ball (𝕂 := ℂ) e (StarAlgEquiv.isometry e).continuous b
    (by rw [expSeries_radius_eq_top]; exact edist_lt_top _ _)).symm

theorem unitary_left (x : ℕ → A) (h : ∀ i, x i ∈ skewAdjoint A) (i : ℕ) :
    left x i ∈ unitary A := by
  letI : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ _
  exact unit _ (fun j => exp_mem_unitary_of_mem_skewAdjoint (h j)) i

theorem fuse (x y : ℕ → A) (h : ∀ i, x i ∈ skewAdjoint A) (n : ℕ) :
    left x n * left (turned x y) n = product (fine x y) n := by
  induction n with
  | zero => simp [left,product]
  | succ n ih =>
    have u := unitary_left x h n
    have e (z : ℕ → A) : left z (n+1) = exp (z n) * left z n := rfl
    rw [e,e,turned,conjugate u,product,← ih,fine]
    simp only [← mul_assoc]
    rw [mul_assoc (exp (x n)) (left x n) (star (left x n)),u.2,mul_one]

theorem recover (x y : ℕ → A) (h : ∀ i, x i ∈ skewAdjoint A) (n : ℕ) :
    left (turned x y) n = star (left x n) * product (fine x y) n := by
  rw [← fuse x y h,← mul_assoc,(unitary_left x h n).1,one_mul]

end
end Microstates.ProductFusion
