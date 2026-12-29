import Microstates.JetWick

/-! Monic Wick polynomials with variance given by the trace of each block. -/
namespace Microstates.CornerWick
open CutJet JetLinear Repack CutCovariance
noncomputable section
variable {A I : Type} [CStarAlgebra A] [Fintype I] (p : I → A) (τ : A →ₗ[ℂ] ℂ) (x : A)

def q (i : I) : ℕ → A
  | 0 => p i
  | 1 => p i * x
  | k+2 => q i (k+1) * x - τ (p i) • q i k

def Centered : Prop := ∀ i k, τ (q p τ x i (k+1)) = 0

def Good (y : A) (e : Cuts A) : Prop :=
  ∀ i k, τ (q p τ x i (k+1) * y) = e 0 (q p τ x i k) 1

omit [Fintype I] in
theorem step (i : I) (k : ℕ) :
    q p τ x i (k+1) * x = q p τ x i (k+2) + τ (p i) • q p τ x i k := by
  rw [q, sub_add_cancel]

open scoped Classical

omit [Fintype I] in
theorem right (h : Blocks p) (hc : ∀ i, p i*x = x*p i) (i j : I) (k : ℕ) :
    q p τ x i k * p j = if i = j then q p τ x i k else 0 := by
  classical
  induction k using Nat.twoStepInduction with
  | zero =>
    rw [q]
    split
    · next e => subst j; exact h.idem i
    · next e => exact h.orth i j e
  | one =>
    rw [q, mul_assoc, ← hc, ← mul_assoc]
    by_cases eq : i = j
    · subst j; simp [h.idem]
    · simp [h.orth i j eq, eq]
  | more k a b =>
    rw [q, sub_mul, smul_mul_assoc, mul_assoc, ← hc, ← mul_assoc, a, b]
    split <;> simp

theorem evaluate (h : Blocks p) (hc : ∀ i, p i*x = x*p i) (i : I) (k : ℕ) (y : A) :
    corner p τ (q p τ x i k) y = τ (q p τ x i k) * τ (p i*y) := by
  classical
  simp [corner, right p τ x h hc, apply_ite τ, ite_mul]

theorem raise (h : Blocks p) (hc : ∀ i, p i*x = x*p i) (hz : Centered p τ x)
    {y : A} {e : Cuts A} (he : Bi e) (g : Good p τ x y e) (d : Cuts A)
    (hd : ∀ a b, d 0 a b = corner p τ a b) :
    Good p τ x (x*y) (prod x y d e) := by
  intro i k
  rw [prod, mul_one, hd, evaluate p τ x h hc, ← mul_assoc, step,
    add_mul, smul_mul_assoc, map_add, map_smul, smul_eq_mul, g]
  cases k with
  | zero =>
    change e 0 (p i*x) 1 + τ (p i) * τ (p i*y) = τ (p i) * τ (p i*y) + e 0 (p i*x) 1
    exact add_comm _ _
  | succ k =>
    rw [hz i k, zero_mul, zero_add, step, he.addL, he.scaleL, g]

end
end Microstates.CornerWick
