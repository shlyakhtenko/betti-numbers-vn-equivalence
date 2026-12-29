import Microstates.GaussianEntry
import Microstates.TraceRecursion
import Mathlib.Data.Matrix.Basis

namespace Microstates.WordDerivative
open MatrixTuple GUE GaussianEntry UniformLift MicrostateProfile TraceRecursion
noncomputable section
variable {N n r : ℕ} {j : ℕ} {a b : Fin N} {U V P Q : Sample N → Mat N}

def matrixDiff (j : ℕ) (a b : Fin N) (U V : Sample N → Mat N) : Prop :=
  ∀ c d, diff j a b (fun ω => U ω c d) (fun ω => V ω c d)

theorem mul (h : matrixDiff j a b U V) (k : matrixDiff j a b P Q) :
    matrixDiff j a b (fun ω => U ω * P ω) (fun ω => V ω * P ω + U ω * Q ω) := by
  intro c d
  simp only [Matrix.add_apply,Matrix.mul_apply,← Finset.sum_add_distrib]
  exact EntryDerivative.sum Finset.univ (fun l ω => U ω c l * P ω l d)
    (fun l ω => V ω c l * P ω l d + U ω c l * Q ω l d)
    (fun l _ => EntryDerivative.mul (h c l) (k l d))

def data (r : ℕ) (x : Space n N) (ω : Sample N) :=
  matrix (combine x (sampleMatrix N ω) r)

def unit (a b : Fin N) : Mat N := Matrix.single b a (N:ℂ)⁻¹

theorem letter (hN : 0 < N) (x : Space n N) (j : Fin r) (a b : Fin N) (i : Fin (n+r)) :
    matrixDiff j.val a b (fun ω => data r x ω i)
      (fun _ => if i = Fin.natAdd n j then unit a b else 0) := by
  intro c d
  cases i using Fin.addCases with
  | left k =>
    have hne : Fin.castAdd r k ≠ Fin.natAdd n j := by
      intro h
      have he := congrArg Fin.val h
      simp only [Fin.val_castAdd,Fin.val_natAdd] at he
      omega
    simp only [data,matrix_combine,joint,Fin.append_left,hne,if_false,
      Matrix.zero_apply]
    exact EntryDerivative.const _ _ _ _ _
  | right k =>
    have h := entry hN j.val k.val a b c d
    by_cases hk : k = j
    · subst k
      simpa [data,matrix_combine,joint,unit,Matrix.single_apply,eq_comm] using h
    · have hn : k.val ≠ j.val := fun he => hk (Fin.ext he)
      simpa [data,matrix_combine,joint,hn,hk] using h

def derivative (Y : Fin (n+r) → Mat N) (j : Fin r) (a b : Fin N) (w : List (Fin (n+r))) :=
  ((cuts (Fin.natAdd n j) w).map fun q => word Y q.1 * unit a b * word Y q.2).sum

theorem cons (Y : Fin (n+r) → Mat N) (j : Fin r) (a b : Fin N) (i : Fin (n+r))
    (w : List (Fin (n+r))) :
    derivative Y j a b (i :: w) =
      (if i = Fin.natAdd n j then unit a b else 0) * word Y w + Y i * derivative Y j a b w := by
  have he (l : List (List (Fin (n+r)) × List (Fin (n+r)))) :
      ((l.map fun q => (i :: q.1,q.2)).map fun q => word Y q.1 * unit a b * word Y q.2).sum =
        Y i * (l.map fun q => word Y q.1 * unit a b * word Y q.2).sum := by
    induction l with
    | nil => simp
    | cons q l ih =>
      simp only [List.map_cons,List.sum_cons]
      rw [ih]
      simp only [word_cons,mul_add,mul_assoc]
  rw [derivative,cuts,List.map_append,List.sum_append,he]
  split_ifs <;> simp [derivative]

theorem words (hN : 0 < N) (x : Space n N) (j : Fin r) (a b : Fin N)
    (w : List (Fin (n+r))) :
    matrixDiff j.val a b (fun ω => word (data r x ω) w)
      (fun ω => derivative (data r x ω) j a b w) := by
  induction w with
  | nil =>
    intro c d
    simp only [word_nil,derivative,cuts,List.map_nil,List.sum_nil,Matrix.zero_apply]
    exact EntryDerivative.const _ _ _ _ _
  | cons i w ih =>
    simp_rw [word_cons,cons]
    exact mul (letter hN x j a b i) ih

end
end Microstates.WordDerivative
