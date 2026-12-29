import Microstates.WordDerivative
import Microstates.TraceProducts

namespace Microstates.TraceDerivative
open MatrixTuple GUE GaussianEntry WordDerivative TraceProducts MicrostateProfile TraceRecursion
noncomputable section
variable {N n r : ℕ} {j : ℕ} {a b : Fin N} {U V : Sample N → Mat N}

theorem normalized (h : matrixDiff j a b U V) :
    diff j a b (fun ω => tr (U ω)) (fun ω => tr (V ω)) := by
  have hh := EntryDerivative.sum Finset.univ (fun k ω => U ω k k) (fun k ω => V ω k k)
    (fun k _ => h k k)
  simpa only [tr,Matrix.trace,Matrix.diag_apply,div_eq_mul_inv,mul_zero,add_zero] using
    EntryDerivative.mul hh (EntryDerivative.const _ _ _ _ (N:ℂ)⁻¹)

def variation (Y : Fin (n+r) → Mat N) (j : Fin r) (a b : Fin N) :
    Words (Fin (n+r)) → ℂ
  | [] => 0
  | w :: p => tr (derivative Y j a b w) * product tr Y p +
      tr (word Y w) * variation Y j a b p

theorem traces (hN : 0 < N) (x : Space n N) (j : Fin r) (a b : Fin N)
    (p : Words (Fin (n+r))) :
    diff j.val a b (random r x p) (fun ω => variation (data r x ω) j a b p) := by
  induction p with
  | nil => exact EntryDerivative.const _ _ _ _ 1
  | cons w p ih =>
    exact EntryDerivative.mul (normalized (words hN x j a b w)) ih

def term (Y : Fin (n+r) → Mat N) (j : Fin r) (a b : Fin N) (w : List (Fin (n+r)))
    (p : Words (Fin (n+r))) :=
  derivative Y j a b w b a * product tr Y p +
    word Y w b a * variation Y j a b p

theorem coefficient (hN : 0 < N) (x : Space n N) (j : Fin r) (a b : Fin N)
    (w : List (Fin (n+r))) (p : Words (Fin (n+r))) :
    diff j.val a b (fun ω => word (data r x ω) w b a * random r x p ω)
      (fun ω => term (data r x ω) j a b w p) :=
  EntryDerivative.mul (words hN x j a b w b a) (traces hN x j a b p)

end
end Microstates.TraceDerivative
