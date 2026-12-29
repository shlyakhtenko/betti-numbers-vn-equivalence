import Microstates.SoficGram

namespace Microstates.SoficBlocks
open SoficNet SoficPairs MatrixTuple PositiveMatrix FunctionalCutoff Blocks
open scoped Matrix ComplexOrder
noncomputable section
variable {G : Type} [Group G] [DecidableEq G] {M : Models G} {n k m : ℕ}

abbrev Rect (M : Models G) (k n : ℕ) := ∀ j : Index G,
  Matrix (Fin k × Fin (M.N j)) (Fin n × Fin (M.N j)) ℂ

def part (A : Rect M k n) (i : Fin k) (l : Fin n) : Family M :=
  fun j => Matrix.of fun r s => A j (i,r) (l,s)

omit [DecidableEq G] in
theorem multiply (A : Rect M k n) (B : Rect M n m) (i : Fin k) (l : Fin m) :
    part (fun j => A j * B j) i l = ∑ t, part A i t * part B t l := by
  funext j
  ext r s
  simp only [part,Matrix.of_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    Finset.sum_apply,Pi.mul_apply,Matrix.sum_apply]

omit [DecidableEq G] in
theorem transpose (A : Rect M k n) (i : Fin n) (l : Fin k) :
    part (fun j => (A j)ᴴ) i l = star (part A l i) := rfl

omit [DecidableEq G] in
theorem identity (i l : Fin n) :
    part (M := M) (fun _ => 1) i l = if i = l then 1 else 0 := by
  split_ifs with h
  · subst l
    funext j
    ext r s
    simp [part,Matrix.one_apply]
  · funext j
    ext r s
    simp [part,h]

variable {D : Matrix (Fin k) (Fin n) (MonoidAlgebra ℤ G)} {A : Rect M k n}
  (ha : ∀ i l, Match M (IntegralRows.evaluate (D i l)) (part A i l))
include ha

theorem square (i l : Fin n) :
    Match M (block (gram (op D)) i l) (part (fun j => (A j)ᴴ * A j) i l) := by
  rw [SoficGram.formula,multiply]
  apply SoficPairs.sum
  intro t
  rw [transpose]
  exact product (SoficPairs.adjoint (ha t i)) (ha t l)

theorem powers (p : ℕ) (i l : Fin n) :
    Match M (block (gram (op D) ^ p) i l) (part (fun j => ((A j)ᴴ * A j)^p) i l) := by
  induction p generalizing i l with
  | zero =>
    simp only [pow_zero,block_one,identity]
    split
    · exact SoficPairs.unit
    · exact Match.zero
  | succ p ih =>
    simp only [pow_succ,block_mul]
    rw [multiply]
    exact SoficPairs.sum _ fun t => product (ih i t) (square ha t l)

end
end Microstates.SoficBlocks
