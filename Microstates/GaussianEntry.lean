import Microstates.EntryDerivative

namespace Microstates.GaussianEntry
open GUE EntryDerivative MeasureTheory
noncomputable section
variable {N : ℕ}

def scale (N : ℕ) : ℂ := (N:ℂ)⁻¹ * (Real.sqrt N:ℂ) / 2
def left (N : ℕ) := scale N * (1 + Complex.I)
def right (N : ℕ) := scale N * (1 - Complex.I)

theorem decode (j : ℕ) (a b : Fin N) (ω : Sample N) :
    (sampleMatrix N ω j).val a b =
      left N * (ω (j,a,b):ℂ) + right N * (ω (j,b,a):ℂ) := by
  change (N:ℝ)⁻¹ • (⟨(ω (j,a,b) + ω (j,b,a)) * Real.sqrt N / 2,
    (ω (j,a,b) - ω (j,b,a)) * Real.sqrt N / 2⟩ : ℂ) = _
  rw [← Complex.coe_smul,smul_eq_mul,← Complex.re_add_im (⟨_,_⟩ : ℂ)]
  simp [left,right,scale]
  ring

theorem contract (hN : 0 < N) (x y : ℂ) :
    left N * (left N * x + right N * y) + right N * (left N * y + right N * x) =
      (N:ℂ)⁻¹ * y := by
  have he : 4 * scale N ^ 2 = (N:ℂ)⁻¹ := by
    have hs : (Real.sqrt N : ℂ)^2 = N := by
      exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg N)
    unfold scale
    rw [div_pow,mul_pow,hs]
    have hn : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    field_simp
    ring
  unfold left right
  rw [← he]
  linear_combination (2 * scale N ^ 2 * (x-y)) * Complex.I_sq

abbrev diff (j : ℕ) (a b : Fin N) :=
  along (j,a,b) (j,b,a) (left N) (right N)

theorem entry (hN : 0 < N) (j k : ℕ) (a b c d : Fin N) :
    diff j a b (fun ω => (sampleMatrix N ω k).val c d)
      (fun _ => if (k,c,d) = (j,b,a) then (N:ℂ)⁻¹ else 0) := by
  simp_rw [decode]
  have h₁ : (k,d,c) = (j,a,b) ↔ (k,c,d) = (j,b,a) := by simp [and_comm]
  have h₂ : (k,d,c) = (j,b,a) ↔ (k,c,d) = (j,a,b) := by simp [and_comm]
  have h := linear (j,a,b) (j,b,a) (k,c,d) (k,d,c) (left N) (right N) (left N) (right N)
  simp only [h₁,h₂,contract hN] at h
  simp only [mul_ite,mul_one,mul_zero] at h
  exact h

theorem identity {j : ℕ} {a b : Fin N} {f g : Sample N → ℂ} (h : diff j a b f g) :
    (∫ ω, (sampleMatrix N ω j).val a b * f ω ∂law N) = ∫ ω, g ω ∂law N := by
  simp_rw [decode]
  exact EntryDerivative.identity h

end
end Microstates.GaussianEntry
