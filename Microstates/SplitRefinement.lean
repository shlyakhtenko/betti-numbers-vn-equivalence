import Microstates.SplitTrace

namespace Microstates.SplitRefinement
open NormedSpace
noncomputable section
variable {A : Type*} [CStarAlgebra A]

def product (v : ℕ → A) : ℕ → A
  | 0 => 1
  | n+1 => v n * product v n

def fine (x y : ℕ → A) (n : ℕ) := exp (x n) * exp (y n)
def coarse (x y : ℕ → A) (n : ℕ) := exp (x n + y n)

theorem unit (v : ℕ → A) (h : ∀ i, v i ∈ unitary A) (n : ℕ) :
    product v n ∈ unitary A := by
  induction n with
  | zero => exact (unitary A).one_mem
  | succ n ih => exact mul_mem (h n) ih

variable (τ : A →L[ℂ] ℂ) (ht : ∀ a b, τ (a*b) = τ (b*a)) (h1 : τ 1 = 1)

/-- The past and the current block only need to factor for the indicated products. -/
def Factors (v w : ℕ → A) (n : ℕ) : Prop :=
  ∀ i < n, τ (star (w i)*v i*(product v i*star (product w i))) =
    τ (star (w i)*v i) * τ (product v i*star (product w i))

include ht h1

theorem accumulate [Nontrivial A] (v w : ℕ → A) (hv : ∀ i, v i ∈ unitary A)
    (hw : ∀ i, w i ∈ unitary A) (C : ℝ) (n : ℕ) (hf : Factors τ v w n)
    (hc : ∀ i < n, ‖τ (v i * star (w i)) - 1‖ ≤ C) :
    ‖τ (product v n * star (product w n)) - 1‖ ≤ n * (C * ‖τ‖) := by
  induction n with
  | zero => simp [product,h1]
  | succ n ih =>
    have hs := ih (fun i h => hf i (Nat.lt_succ_of_lt h))
      (fun i h => hc i (Nat.lt_succ_of_lt h))
    let z := product v n * star (product w n)
    have hz : ‖τ z‖ ≤ ‖τ‖ := by
      have hu : z ∈ unitary A := mul_mem (unit v hv n) (Unitary.star_mem (unit w hw n))
      simpa only [CStarRing.norm_of_mem_unitary hu,mul_one] using τ.le_opNorm z
    have he : τ (product v (n+1) * star (product w (n+1))) - 1 =
        (τ (v n * star (w n)) - 1) * τ z + (τ z - 1) := by
      rw [product,product,star_mul,← mul_assoc,ht _ (star (w n)),← mul_assoc,← mul_assoc,
        mul_assoc _ (product v n),hf n (Nat.lt_succ_self n),ht (star (w n))]
      unfold z
      ring
    rw [he,Nat.cast_succ,add_mul,one_mul,add_comm ((n:ℝ) * _)]
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    exact add_le_add (mul_le_mul (hc n (Nat.lt_succ_self n)) hz (norm_nonneg _)
      ((norm_nonneg _).trans (hc n (Nat.lt_succ_self n)))) hs

theorem bound [Nontrivial A] (x y : ℕ → A)
    (hx : ∀ i, x i ∈ skewAdjoint A) (hy : ∀ i, y i ∈ skewAdjoint A)
    (n : ℕ) (hf : Factors τ (fine x y) (coarse x y) n)
    (r : ℝ) (hr : ∀ i < n, ‖x i‖ * ‖y i‖ ≤ r) :
    ‖τ (product (fine x y) n * star (product (coarse x y) n)) - 1‖ ≤
      n * (‖τ‖ * (2 * r)^2 * ‖τ‖) := by
  letI : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  refine accumulate τ ht h1 (fine x y) (coarse x y) (fun i => mul_mem (exp_mem_unitary_of_mem_skewAdjoint (hx i))
    (exp_mem_unitary_of_mem_skewAdjoint (hy i)))
    (fun i => exp_mem_unitary_of_mem_skewAdjoint (add_mem (hx i) (hy i))) _ n hf ?_
  intro i hi
  have h := SplitTrace.quartic τ ht (hx i) (hy i)
  rw [h1] at h
  rw [fine,coarse,star_exp,skewAdjoint.mem_iff.mp (add_mem (hx i) (hy i))]
  exact h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hr i hi) (by norm_num)) 2)
    (norm_nonneg _))

end
end Microstates.SplitRefinement
