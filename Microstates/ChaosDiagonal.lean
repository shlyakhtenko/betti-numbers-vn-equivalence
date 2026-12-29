import Microstates.ChaosBisection

namespace Microstates.ChaosDiagonal
open TraceDistance TraceProjection InverseRotation StepIsometry
noncomputable section
variable {A I : Type*} [CStarAlgebra A] {τ : A →ₗ[ℂ] ℂ}
  {W : ℝ → StarSubalgebra ℂ A} {S : ℝ → I → A}
  {a b c d : ℝ} {x y r s : A} {i j : I}

open ChaosWord ChaosInterval ChaosParseval
variable {n m : ℕ} {t : ℝ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : A →ₗ[ℂ] H) (hJ : ∀ x y, inner ℂ (J x) (J y) = τ (star x * y))
    (hn : ∀ x, ‖J x‖ ≤ ‖x‖) [DecidableEq I]
    (ht : FaithfulTrace τ) (hs : Increments τ W S)
    (sa : ∀ t ≥ 0, ∀ i, star (S t i) = S t i)
    (hb : ∀ a b, 0 ≤ a → a ≤ b → ∀ i, ‖S b i - S a i‖ ≤ 2 * Real.sqrt (b-a))

def raw (S : ℝ → I → A) (i j : I) (x y : A) (a b : ℝ) :=
  (S b i - S a i) * x * (S b j - S a j) * y

def coeff (τ : A →ₗ[ℂ] ℂ) (i j : I) (x : A) (a b : ℝ) : ℂ :=
  if i = j then ((b-a : ℝ) : ℂ) * τ x else 0

def err (τ : A →ₗ[ℂ] ℂ) (S : ℝ → I → A) (i j : I) (x y : A) (a b : ℝ) :=
  raw S i j x y a b - coeff τ i j x a b • y

include hJ ht hs sa in
theorem centered (ha : 0 ≤ a) (hab : a ≤ b) (hx : x ∈ W a) (hy : y ∈ W a)
    (z : A) (hz : z ∈ W a) : inner ℂ (J z) (J (err τ S i j x y a b)) = 0 := by
  have he := hs.covariance a b ha hab i j x hx _ (mul_mem hy (star_mem hz))
  rw [star_sub, sa b (ha.trans hab) i, sa a ha i] at he
  rw [hJ, ht.trace, err, sub_mul, map_sub, raw, mul_assoc _ y, he,
    smul_mul_assoc, map_smul, smul_eq_mul, coeff]
  split <;> simp

include hs in
theorem adaptedErr (ha : 0 ≤ a) (hab : a ≤ b) (hx : x ∈ W a) (hy : y ∈ W a) :
    err τ S i j x y a b ∈ W b := by
  have e (k : I) : S b k - S a k ∈ W b :=
    sub_mem (hs.adapted b (ha.trans hab) k) (hs.mono hab (hs.adapted a ha k))
  exact sub_mem (mul_mem (mul_mem (mul_mem (e i) (hs.mono hab hx)) (e j)) (hs.mono hab hy))
    ((W b).smul_mem (hs.mono hab hy) _)

omit [DecidableEq I] in
include hn hb in
theorem bound (ha : 0 ≤ a) (hab : a ≤ b) :
    ‖J (raw S i j x y a b)‖ ≤ (4 * ‖x‖ * ‖y‖) * (b-a) := by
  apply (hn _).trans
  unfold raw
  calc
    _ ≤ (‖S b i - S a i‖ * ‖x‖ * ‖S b j - S a j‖) * ‖y‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)))
        (norm_nonneg _))
    _ ≤ 2 * Real.sqrt (b-a) * ‖x‖ * (2 * Real.sqrt (b-a)) * ‖y‖ := by
      gcongr <;> exact hb a b ha hab _
    _ = _ := by
      linear_combination (4 * ‖x‖ * ‖y‖) * Real.sq_sqrt (sub_nonneg.mpr hab)

include hJ hn ht hs sa hb in
theorem estimate (ha : 0 ≤ a) (hab : a ≤ b) (hx : x ∈ W a) (hy : y ∈ W a) :
    ‖J (err τ S i j x y a b)‖^2 ≤ (4 * ‖x‖ * ‖y‖)^2 * (b-a)^2 := by
  let z := coeff τ i j x a b • y
  have ho := centered (i := i) (j := j) J hJ ht hs sa ha hab hx hy z ((W a).smul_mem hy _)
  have e := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
  rw [← map_add, show z + err τ S i j x y a b = raw S i j x y a b by
    unfold z err; abel, ← sq, ← sq, ← sq] at e
  rw [← mul_pow]
  exact (le_add_of_nonneg_left (sq_nonneg (‖J z‖))).trans
    (e.ge.trans (pow_le_pow_left₀ (norm_nonneg _) (bound J hn hb ha hab) _))

end
end Microstates.ChaosDiagonal
