import Microstates.CharacterBlocks
import Mathlib.Data.ZMod.Basic

namespace Microstates.CyclicSlices
open Multiplicative CharacterBlocks
open scoped Classical
noncomputable section
variable {A : Type} [CStarAlgebra A] {n : ℕ} [NeZero n]

def cyclic (u : unitary A) (hu : u^n = 1) : Multiplicative (ZMod n) →* unitary A where
  toFun g := u ^ g.toAdd.val
  map_one' := by simp
  map_mul' := by
    intro a b
    rw [toAdd_mul,ZMod.val_add,← pow_add]
    generalize a.toAdd.val + b.toAdd.val = k
    calc
      _ = u ^ (k % n) * (u^n)^(k/n) := by rw [hu,one_pow,mul_one]
      _ = u ^ k := by rw [← pow_mul,← pow_add,Nat.mod_add_div]

structure Partition (τ : A →ₗ[ℂ] ℂ) (I : Type) [Fintype I] where
  p : I → A
  adj : ∀ i, star (p i) = p i
  idem : ∀ i, p i * p i = p i
  orth : ∀ i j, i ≠ j → p i * p j = 0
  total : ∑ i, p i = 1
  weight : ∀ i, τ (p i) = (Fintype.card I : ℂ)⁻¹

theorem partition (τ : A →ₗ[ℂ] ℂ) (hτ : τ 1 = 1) (I : Type) [Fintype I] [Nonempty I]
    (u : unitary A) (hu : u ^ Fintype.card I = 1)
    (ht : ∀ k : ℕ, 0 < k → k < Fintype.card I → τ (u.val ^ k) = 0) :
    Nonempty (Partition τ I) := by
  let m := Fintype.card I
  let v := cyclic u hu
  let e : I ≃ AddChar (ZMod m) ℂ := Fintype.equivOfCardEq (by simp [m])
  refine ⟨⟨fun i => block v (e i),fun i => adj v _,fun i => idem v _,
    fun i j h => orthogonal v _ _ (e.injective.ne h),?_,?_⟩⟩
  · exact (Equiv.sum_comp e (block v)).trans (total v)
  · intro i
    rw [weight v τ hτ _ (e i),ZMod.card]
    intro d hd
    have h : 0 < d.val := Nat.pos_of_ne_zero (fun z => hd (by rw [← ZMod.natCast_zmod_val d,z,Nat.cast_zero]))
    exact ht d.val h d.val_lt

end
end Microstates.CyclicSlices
