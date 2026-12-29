import Microstates.AllMoments
import Microstates.TraceProducts

namespace Microstates.TraceIntegrability
open MeasureTheory MatrixTuple UniformLift GUE TraceProducts MicrostateProfile AllMoments
variable {N n : ℕ}

theorem entry (j : ℕ) (a b : Fin N) :
    finite (fun ω => (sampleMatrix N ω j).val a b) := by
  have he (ω : Sample N) : (sampleMatrix N ω j).val a b =
      ((N : ℂ)⁻¹ * (((ω (j,a,b) : ℂ) + ω (j,b,a)) * (Real.sqrt N : ℂ) * 2⁻¹ +
        ((ω (j,a,b) : ℂ) - ω (j,b,a)) * (Real.sqrt N : ℂ) * 2⁻¹ * Complex.I)) := by
    change (N:ℝ)⁻¹ • (⟨(ω (j,a,b) + ω (j,b,a)) * Real.sqrt N / 2,
      (ω (j,a,b) - ω (j,b,a)) * Real.sqrt N / 2⟩ : ℂ) = _
    rw [← Complex.coe_smul,smul_eq_mul,← Complex.re_add_im (⟨_,_⟩ : ℂ)]
    simp [div_eq_mul_inv]
  simp_rw [he]
  have h₁ := coord (N := N) (j,a,b)
  have h₂ := coord (N := N) (j,b,a)
  exact mul (const _) (add (mul (mul (add h₁ h₂) (const _)) (const _))
    (mul (mul (mul (sub h₁ h₂) (const _)) (const _)) (const _)))

theorem word_entry (r : ℕ) (x : Space n N) (p : List (Fin (n+r))) (a b : Fin N) :
    finite (fun ω => word (matrix (combine x (sampleMatrix N ω) r)) p a b) := by
  induction p generalizing a with
  | nil => exact const _
  | cons i p ih =>
    simp only [word_cons,Matrix.mul_apply]
    refine AllMoments.sum Finset.univ (fun l ω => matrix (combine x (sampleMatrix N ω) r) i a l *
      word (matrix (combine x (sampleMatrix N ω) r)) p l b) fun l _ => mul ?_ (ih l)
    simp_rw [matrix_combine]
    cases i using Fin.addCases with
    | left j => simp only [joint,Fin.append_left]; exact const _
    | right j => simp only [joint,Fin.append_right]; exact entry j.val a l

theorem trace (r : ℕ) (x : Space n N) (p : List (Fin (n+r))) :
    finite (fun ω => tr (word (matrix (combine x (sampleMatrix N ω) r)) p)) := by
  simp only [tr,Matrix.trace,Matrix.diag_apply,div_eq_mul_inv]
  exact mul (AllMoments.sum Finset.univ (fun a ω =>
    word (matrix (combine x (sampleMatrix N ω) r)) p a a) (fun a _ => word_entry r x p a a))
    (const _)

theorem products (r : ℕ) (x : Space n N) (p : List (List (Fin (n+r)))) :
    finite (random r x p) := by
  induction p with
  | nil => exact const 1
  | cons w p ih => exact mul (trace r x w) ih

theorem integrable (r : ℕ) (x : Space n N) (p : List (List (Fin (n+r)))) :
    Integrable (random r x p) (law N) := AllMoments.integrable (products r x p)

end Microstates.TraceIntegrability
