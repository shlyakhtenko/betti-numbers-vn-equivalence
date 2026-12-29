import Microstates.SoficModels
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

namespace Microstates.PermError
open Equiv SoficModels
noncomputable section
variable {G : Type} [Group G] {N : ℕ} {p : G → Perm (Fin N)} {s : Set G} {δ : ℝ}

def err (a b : Perm (Fin N)) : ℝ := ({i | a i ≠ b i} : Set (Fin N)).ncard

theorem cover (a b c : Set (Fin N)) (h : a ⊆ b ∪ c) :
    (a.ncard : ℝ) ≤ b.ncard + (c.ncard : ℝ) := by
  exact_mod_cast (Set.ncard_le_ncard h).trans (Set.ncard_union_le _ _)

theorem left (hp : Good s δ p) {x g : G} (hx : x ∈ s) (hg : g ∈ s)
    (a : Perm (Fin N)) : err (p x * a) (p (x*g)) ≤ err a (p g) + δ*N := by
  refine le_trans (cover _ _ {i | p (x*g) i ≠ p x (p g i)} ?_)
    (add_le_add le_rfl (hp.mul x hx g hg).le)
  intro i hi
  by_cases h : a i = p g i
  · exact Or.inr (fun he => hi (by rw [Perm.mul_apply, h, ← he]))
  exact Or.inl h

theorem inverse (hp : Good s δ p) {x g : G} (hx : x ∈ s) (hg : x⁻¹*g ∈ s)
    (a : Perm (Fin N)) : err ((p x)⁻¹ * a) (p (x⁻¹*g)) ≤ err a (p g) + δ*N := by
  refine le_trans (cover _ _ {i | p (x*(x⁻¹*g)) i ≠ p x (p (x⁻¹*g) i)} ?_)
    (add_le_add le_rfl (hp.mul x hx _ hg).le)
  intro i hi
  by_cases h : a i = p g i
  · right
    intro he
    rw [mul_inv_cancel_left] at he
    apply hi
    rw [Perm.mul_apply, h, he]
    exact (p x).symm_apply_apply _
  exact Or.inl h

theorem fixed (hp : Good s δ p) {g : G} (hg : g ∈ s) (hne : g ≠ 1)
    (a : Perm (Fin N)) :
    ((Function.fixedPoints a).ncard : ℝ) ≤ err a (p g) + δ*N := by
  refine le_trans (cover _ _ {i | p g i = i} ?_)
    (add_le_add le_rfl (hp.fixed g hg hne).le)
  intro i hi
  by_cases h : a i = p g i
  · exact Or.inr (h.symm.trans hi)
  exact Or.inl h

theorem unit (a : Perm (Fin N)) :
    ((Function.fixedPoints a).ncard : ℝ) + err a 1 = N := by
  have h := Set.ncard_add_ncard_compl (Function.fixedPoints a)
  rw [Nat.card_fin] at h
  unfold err
  exact_mod_cast h

end
end Microstates.PermError
