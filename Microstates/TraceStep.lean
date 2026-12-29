import Microstates.SpectralStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Microstates.TraceStep
open scoped ComplexOrder
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : VonNeumannAlgebra H)
local notation "A" => N.toStarSubalgebra
local notation "Op" => H →L[ℂ] H

theorem approx (f g : A →ₗ[ℝ] ℝ) (hf : Monotone f) (hg : Monotone g)
    (h : ∀ p : A, star p = p → p*p = p → f p ≤ g p)
    (t : ℝ) (ht : 0 < t) (n : ℕ) (x : A) (hx : 0 ≤ x)
    (hu : x.val ≤ ((n+1 : ℝ)*t) • (1 : Op)) : f x ≤ g x + t*f 1 := by
  induction n generalizing x with
  | zero =>
    simp only [Nat.cast_zero,zero_add,one_mul] at hu
    have h₁ := hf (show x ≤ t • (1 : A) from hu)
    have h₂ := hg hx
    rw [map_zero] at h₂
    rw [map_smul,smul_eq_mul] at h₁
    exact h₁.trans (le_add_of_nonneg_left h₂)
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hu
    have hb : t ≤ (n+1 : ℝ)*t := by
      rw [add_mul,one_mul]
      exact le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) ht.le)
    obtain ⟨p,hp,sp,ep,hl,hr⟩ := SpectralStep.reduce N x.val x.property hx t _ ht.le hb hu
    let z : A := ⟨p,hp⟩
    have h₁ := ih (x-t • z) hl hr
    rw [map_sub,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at h₁
    have h₂ := mul_le_mul_of_nonneg_left (h z (Subtype.ext sp) (Subtype.ext ep)) ht.le
    linarith

theorem extend (f g : A →ₗ[ℝ] ℝ) (hf : Monotone f) (hg : Monotone g)
    (h : ∀ p : A, star p = p → p*p = p → f p ≤ g p)
    (x : A) (hx : 0 ≤ x) : f x ≤ g x := by
  by_contra! hn
  have h1 := hf (show (0 : A) ≤ 1 from (zero_le_one : (0 : Op) ≤ 1))
  rw [map_zero] at h1
  let t := (f x - g x)/(f 1 + 1)
  have ht : 0 < t := div_pos (sub_pos.mpr hn) (by linarith)
  have he : t*(f 1 + 1) = f x - g x := div_mul_cancel₀ _ (by linarith)
  obtain ⟨n,hm⟩ := exists_nat_gt (‖x.val‖/t)
  have bound := (IsSelfAdjoint.of_nonneg (show 0 ≤ x.val from hx)).le_algebraMap_norm_self
  rw [Algebra.algebraMap_eq_smul_one] at bound
  have hle : ‖x.val‖ ≤ (n+1 : ℝ)*t := by linarith [(div_lt_iff₀ ht).mp hm]
  have ha := approx N f g hf hg h t ht n x hx
    (bound.trans (smul_le_smul_of_nonneg_right hle zero_le_one))
  linarith

end Microstates.TraceStep
