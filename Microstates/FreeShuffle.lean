import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite

/-! The free-generator reindexing of Lemma 5.9. The left summand is
the existing free complement and the right one is the new complement. -/
namespace Microstates.FreeShuffle
open Filter

def shuffle (l : ℕ) : ℕ ≃ ℕ ⊕ ℕ where
  toFun n := if n < l then .inl n else
    if (n-l)%2 = 0 then .inl (l+(n-l)/2) else .inr ((n-l)/2)
  invFun := Sum.elim (fun n => if n < l then n else l + 2*(n-l)) (fun n => l + 2*n + 1)
  left_inv := by
    intro n
    dsimp only
    split
    · simp only [Sum.elim_inl]; split_ifs; omega
    split
    · simp only [Sum.elim_inl]; split <;> omega
    · simp only [Sum.elim_inr]; omega
  right_inv := by
    rintro (n|n)
    · simp only [Sum.elim_inl]
      split
      · rfl
      rw [if_neg (by omega),if_pos (by omega)]
      congr 1; omega
    · simp only [Sum.elim_inr]
      rw [if_neg (by omega),if_neg (by omega)]
      congr 1; omega

theorem initial {n l : ℕ} (h : n < l) : shuffle l n = .inl n := by
  simp [shuffle,h]

def iso (l : ℕ) := FreeGroup.freeGroupCongr (shuffle l)

theorem eventually (w : FreeGroup ℕ) :
    ∀ᶠ l in atTop, iso l w = FreeGroup.map (Sum.inl : ℕ → ℕ ⊕ ℕ) w := by
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of i =>
    filter_upwards [eventually_gt_atTop i] with l hl
    simp [iso,FreeGroup.map.of,initial hl]
  | inv_of i =>
    filter_upwards [eventually_gt_atTop i] with l hl
    simp [iso,FreeGroup.map.of,initial hl]
  | mul g h hg hh =>
    filter_upwards [hg,hh] with l hl hl'
    rw [map_mul,map_mul,hl,hl']

end Microstates.FreeShuffle
