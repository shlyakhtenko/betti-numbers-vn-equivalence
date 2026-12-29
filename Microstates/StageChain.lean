import Microstates.TestPropagation

/-! The directed system of iterates of successive connecting homomorphisms. -/
namespace Microstates.StageChain
open TestPropagation
noncomputable section
variable {G : ℕ → Type*} [∀ i, Group (G i)] (r : ∀ n, G n →* G (n+1))

def maps (i n : ℕ) (h : i ≤ n) : G i →* G n where
  toFun x := carry (fun k => r k) i x n h
  map_one' := by
    induction n,h using Nat.le_induction with
    | base => rw [carry,Nat.leRecOn_self]
    | succ n h ih =>
      unfold carry at *
      simp only [Nat.leRecOn_succ h,ih,map_one]
  map_mul' x y := by
    induction n,h using Nat.le_induction with
    | base => simp only [carry,Nat.leRecOn_self]
    | succ n h ih =>
      unfold carry at *
      simp only [Nat.leRecOn_succ h,ih,map_mul]

instance directed : DirectedSystem G (maps r · · ·) where
  map_self := by
    intro i x
    exact Nat.leRecOn_self (C := G) (next := fun {k} => r k) x
  map_map := by
    intro k j i h h' x
    exact (Nat.leRecOn_trans (C := G) (next := fun {k} => r k) h h' x).symm

theorem successor (i : ℕ) : maps r i (i+1) (Nat.le_succ i) = r i := by
  apply MonoidHom.ext
  intro x
  exact Nat.leRecOn_succ' (C := G) (next := fun {k} => r k) x

end
end Microstates.StageChain
