import Microstates.TraceDerivative

namespace Microstates.TraceContraction
open MatrixTuple WordDerivative
noncomputable section
variable {N : ℕ}

def avg (f : Fin N → Fin N → ℂ) : ℂ := (∑ a, ∑ b, f a b) / N

theorem add (f g : Fin N → Fin N → ℂ) :
    avg (fun a b => f a b + g a b) = avg f + avg g := by
  simp [avg,Finset.sum_add_distrib,add_div]

theorem scale (f : Fin N → Fin N → ℂ) (z : ℂ) :
    avg (fun a b => f a b * z) = avg f * z := by
  simp only [avg, ← Finset.sum_mul]
  ring

theorem pair (A B : Mat N) :
    avg (fun a b => A a b * B b a) = tr (A*B) := by
  simp only [avg,tr,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]

theorem single (A B : Mat N) (a b : Fin N) :
    (A * unit a b * B) b a = A b b * (N:ℂ)⁻¹ * B a a := by
  rw [unit,Matrix.mul_apply,Finset.sum_eq_single a]
  · rw [Matrix.mul_single_apply_same]
  · intro k _ hk
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hk,zero_mul]
  · simp

theorem split (A B : Mat N) :
    avg (N := N) (fun a b => (A * unit a b * B) b a) = tr A * tr B := by
  simp only [single,avg,← Finset.sum_mul, ← Finset.mul_sum,tr,Matrix.trace,Matrix.diag_apply]
  ring

theorem join (A B W : Mat N) :
    avg (fun a b => W b a * tr (A * unit a b * B)) =
      (N:ℂ)⁻¹ ^ 2 * tr (W * B * A) := by
  have h (a b : Fin N) : W b a * tr (A * unit a b * B) =
      (B*A) a b * W b a * (N:ℂ)⁻¹^2 := by
    rw [tr, mul_assoc,Matrix.trace_mul_comm A, mul_assoc,unit,Matrix.trace_single_mul,smul_eq_mul]
    ring
  simp_rw [h]
  rw [scale,pair,mul_comm _ ((N:ℂ)⁻¹^2),tr,tr,Matrix.trace_mul_comm (B*A),mul_assoc]

end
end Microstates.TraceContraction
