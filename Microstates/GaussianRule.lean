import Microstates.SplitJoin
import Microstates.CyclicRecursion

namespace Microstates.GaussianRule
open MatrixTuple WordDerivative TraceDerivative TraceProducts TraceRecursion MicrostateProfile
  RecursiveProducts CyclicRecursion UniformLift GUE MeasureTheory
open TraceContraction
noncomputable section
variable {n r N : ℕ}

theorem average (f : Fin N → Fin N → Sample N → ℂ)
    (h : ∀ a b, Integrable (f a b) (law N)) :
    (∫ ω, avg (fun a b => f a b ω) ∂law N) = avg (fun a b => ∫ ω, f a b ω ∂law N) := by
  unfold avg
  rw [integral_div,integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => h a b))]
  simp_rw [fun a => integral_finsetSum Finset.univ (fun b _ => h a b)]

theorem list (r : ℕ) (x : Space n N) (l : List (Words (Fin (n+r)))) :
    Integrable (fun ω => (l.map fun p => random r x p ω).sum) (law N) ∧
    (∫ ω, (l.map fun p => random r x p ω).sum ∂law N) = (l.map (expect r x)).sum := by
  induction l with
  | nil => simp
  | cons w l ih =>
    simp only [List.map_cons,List.sum_cons]
    have hw := TraceIntegrability.integrable r x w
    exact ⟨hw.add ih.1,by rw [integral_add hw ih.1,ih.2]; rfl⟩

def summand (x : Space n N) (j : Fin r) (w : List (Fin (n+r))) (p : Words (Fin (n+r)))
    (a b : Fin N) (ω : Sample N) :=
  (sampleMatrix N ω j).val a b * (word (data r x ω) w b a * random r x p ω)

theorem leading (x : Space n N) (j : Fin r) (w : List (Fin (n+r))) (p : Words (Fin (n+r)))
    (ω : Sample N) : random r x ((Fin.natAdd n j :: w) :: p) ω =
      avg (fun a b => summand x j w p a b ω) := by
  change tr (data r x ω (Fin.natAdd n j) * word (data r x ω) w) * random r x p ω = _
  have he : data r x ω (Fin.natAdd n j) = (sampleMatrix N ω j).val := by
    simp [data,matrix_combine,joint]
  rw [he,← pair]
  simp only [summand,← mul_assoc]
  rw [scale]

theorem rule (n : ℕ) : matrixRule n := by
  intro N hN r x j w p
  let f := summand x j w p
  let g (a b : Fin N) (ω : Sample N) := term (data r x ω) j a b w p
  have hf (a b : Fin N) : Integrable (f a b) (law N) :=
    AllMoments.integrable (AllMoments.mul (TraceIntegrability.entry j.val a b)
      (AllMoments.mul (TraceIntegrability.word_entry r x w b a) (TraceIntegrability.products r x p)))
  have hg (a b : Fin N) : Integrable (g a b) (law N) :=
    AllMoments.integrable (EntryDerivative.slope (coefficient hN x j a b w p))
  have he (a b : Fin N) : (∫ ω, f a b ω ∂law N) = ∫ ω, g a b ω ∂law N :=
    GaussianEntry.identity (coefficient hN x j a b w p)
  let l := TraceRecursion.split (Fin.natAdd n j) w p
  let t := TraceRecursion.join (Fin.natAdd n j) w p
  have ha (ω : Sample N) : avg (fun a b => g a b ω) =
      (l.map fun q => random r x q ω).sum +
        (N:ℂ)⁻¹^2 * (t.map fun q => random r x q ω).sum :=
    SplitJoin.contract (data r x ω) j w p
  change (∫ ω, random r x ((Fin.natAdd n j :: w) :: p) ω ∂law N) = _
  simp_rw [leading x j w p]
  change (∫ ω, avg (fun a b => f a b ω) ∂law N) = _
  rw [average f hf]
  simp_rw [he]
  rw [← average g hg]
  simp_rw [ha]
  rw [integral_add (list r x l).1 ((list r x t).1.const_mul _),integral_const_mul,
    (list r x l).2,(list r x t).2]

end
end Microstates.GaussianRule
