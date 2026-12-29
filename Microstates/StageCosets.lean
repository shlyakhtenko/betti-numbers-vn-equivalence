import Microstates.StageInclusion
import Mathlib.GroupTheory.GroupAction.Quotient

namespace Microstates.StageCosets
open StagePairs Equiv
noncomputable section
variable {n k : ℕ}

theorem fixes (g : Perm (Points n)) (hg : g ∈ D n k)
    (p : Points n) (h : k ≤ p.1.val) : g p = p := by
  obtain ⟨x,rfl⟩ := hg
  simp [flips,bit,not_lt.mpr h]

theorem faithful (h : k < n) : FaithfulSMul (Perm (Points n)) (Perm (Points n) ⧸ D n k) := by
  constructor
  intro g g' he
  apply Perm.ext
  intro p
  let q : Points n := (⟨k,h⟩,0)
  let a := Equiv.swap q p
  have ea : a q = p := Equiv.swap_apply_left q p
  have eq := he (a : Perm (Points n) ⧸ D n k)
  change ((g*a : Perm (Points n)) : Perm (Points n) ⧸ D n k) = ↑(g'*a) at eq
  have hh := fixes _ (QuotientGroup.eq.mp eq) q (le_refl k)
  have heq := congrArg (g*a) hh
  simpa [Perm.mul_apply, ea] using heq.symm

theorem stage (n : ℕ) : FaithfulSMul (A n) (A n ⧸ D (n+3) n) :=
  faithful (by omega)

end
end Microstates.StageCosets
