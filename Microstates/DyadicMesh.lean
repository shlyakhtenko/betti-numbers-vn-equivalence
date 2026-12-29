import Microstates.SplitRefinement
import Mathlib.Tactic.FieldSimp

namespace Microstates.DyadicMesh
open NormedSpace SplitRefinement
noncomputable section
variable {A : Type} [CStarAlgebra A]

def mesh (t : ℝ) (n i : ℕ) := i * (t / 2^n)

theorem strict {t : ℝ} (ht : 0 < t) (n : ℕ) : StrictMono (mesh t n) := by
  intro i j h
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) (by positivity : 0 < t / 2^n)

@[simp] theorem zero (t : ℝ) (n : ℕ) : mesh t n 0 = 0 := by simp [mesh]

theorem length (t : ℝ) (n i : ℕ) : mesh t n (i+1) - mesh t n i = t / 2^n := by
  simp [mesh,add_mul]

theorem even (t : ℝ) (n i : ℕ) : mesh t (n+1) (2*i) = mesh t n i := by
  simp only [mesh,Nat.cast_mul,Nat.cast_ofNat,pow_succ]
  field_simp

def inc (P : ℝ → A) (t : ℝ) (n i : ℕ) :=
  Complex.I • (P (mesh t n (i+1)) - P (mesh t n i))

def run (P : ℝ → A) (t : ℝ) (n : ℕ) :=
  product (fun i => exp (inc P t n i)) (2^n)

theorem pair (z : ℕ → A) (k : ℕ) :
    product (fun i => exp (z i)) (2*k) =
    product (fine (fun i => z (2*i+1)) (fun i => z (2*i))) k := by
  induction k with
  | zero => simp [product]
  | succ k ih =>
    rw [Nat.mul_succ,product,product,ih,product,fine,mul_assoc]

theorem split (P : ℝ → A) (t : ℝ) (n : ℕ) :
    run P t (n+1) = product (fine (fun i => inc P t (n+1) (2*i+1))
      (fun i => inc P t (n+1) (2*i))) (2^n) := by
  rw [run,pow_succ',pair]

theorem combine (P : ℝ → A) (t : ℝ) (n : ℕ) :
    run P t n = product (coarse (fun i => inc P t (n+1) (2*i+1))
      (fun i => inc P t (n+1) (2*i))) (2^n) := by
  unfold run
  congr 1
  funext i
  rw [coarse,inc,inc,inc,← smul_add,sub_add_sub_cancel,
    show 2*i+1+1 = 2*(i+1) by omega,even,even]

theorem scale (t K L : ℝ) (n : ℕ) :
    ((2^n : ℕ) : ℝ) * (K * (2*(t / 2^(n+1)*L))^2 * K) =
    (K*t*L)^2 * (1/2:ℝ)^n := by
  rw [Nat.cast_pow,Nat.cast_ofNat,pow_succ,one_div,inv_pow]
  field_simp
  ring

end
end Microstates.DyadicMesh
