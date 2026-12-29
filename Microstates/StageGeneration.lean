import Microstates.StageBridge
import Mathlib.GroupTheory.Perm.Sign

namespace Microstates.StageGeneration
open StagePairs StageInclusion StageBridge Equiv
noncomputable section

theorem swap_extend {U V : Type*} [DecidableEq U] [DecidableEq V] {p : V → Prop}
    [DecidablePred p] (e : U ≃ Subtype p) (x y : U) :
    (swap x y).extendDomain e = swap (e x : V) (e y : V) := by
  apply Perm.ext
  intro z
  by_cases h : p z
  · obtain ⟨t,ht⟩ := e.surjective ⟨z,h⟩
    have ez : (e t : V) = z := congrArg Subtype.val ht
    rw [← ez,Perm.extendDomain_apply_image]
    exact ((Subtype.val_injective.comp e.injective).swap_apply x y t).symm
  · rw [Perm.extendDomain_apply_not_subtype _ _ h,swap_apply_of_ne_of_ne]
    · exact fun eq => h (eq.symm ▸ (e x).property)
    · exact fun eq => h (eq.symm ▸ (e y).property)

theorem join {V : Type*} [DecidableEq V] {H : Subgroup (Perm V)} {x y z : V}
    (h : swap x y ∈ H) (k : swap y z ∈ H) : swap x z ∈ H := by
  by_cases e : x = y
  · exact e.symm ▸ k
  by_cases f : x = z
  · subst z; simp; exact H.one_mem
  rw [swap_comm,← swap_mul_swap_mul_swap e f]
  exact H.mul_mem (H.mul_mem k h) k

variable (n : ℕ)

theorem old {p q : P n} (hp : p.1.val < n+3) (hq : q.1.val < n+3) :
    swap p q ∈ (iota n).range := by
  let e := initial (Nat.le_succ (n+3))
  obtain ⟨x,hx⟩ := e.surjective ⟨p,hp⟩
  obtain ⟨y,hy⟩ := e.surjective ⟨q,hq⟩
  refine ⟨swap x y,?_⟩
  change (swap x y).extendDomain e = _
  rw [swap_extend,hx,hy]

theorem generate (H : Subgroup (A (n+1))) (ha : (iota n).range ≤ H)
    (h1 : swap (first n 0) (last n 0) ∈ H)
    (h2 : swap (second n 0) (last n 1) ∈ H) : H = ⊤ := by
  have star (p : P n) : swap (first n 0) p ∈ H := by
    by_cases h : p.1.val < n+3
    · exact ha (old n (by simp [first]) h)
    have e : p = last n p.2 := Prod.ext (Fin.ext (by simp [last]; omega)) rfl
    have cases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rw [e]
    rcases cases p.2 with he | he
    · rw [he]; exact h1
    · rw [he]; exact join (ha (old n (by simp [first]) (by simp [second]))) h2
  apply top_unique
  intro g _
  induction g using Perm.swap_induction_on with
  | one => exact H.one_mem
  | swap_mul g x y _ ih =>
    apply H.mul_mem _ (ih (Subgroup.mem_top g))
    exact join (by rw [swap_comm]; exact star x) (star y)

theorem conjugates (H : Subgroup (A (n+1))) (ha : (iota n).range ≤ H)
    (hc : ∀ d ∈ D (n+4) (n+2), bridge n * d * (bridge n)⁻¹ ∈ H) : H = ⊤ := by
  have h (i : Fin (n+2)) : transposition (Fin.castLE (show n+2 ≤ n+4 by omega) i) ∈
      D (n+4) (n+2) := ⟨_,single _ i⟩
  have e : bridge n (first n 0) = first n 0 := by
    unfold bridge
    rw [Perm.mul_apply,swap_apply_of_ne_of_ne (a := second n 1),swap_apply_of_ne_of_ne]
    all_goals simp [first,second,last,Fin.ext_iff]
  have f : bridge n (second n 0) = second n 0 := by
    unfold bridge
    rw [Perm.mul_apply,swap_apply_of_ne_of_ne (a := second n 1),swap_apply_of_ne_of_ne]
    all_goals simp [first,second,last,Fin.ext_iff]
  apply generate n H ha
  · rw [← e,← first_out,swap_apply_apply]
    exact hc _ (h ⟨n,by omega⟩)
  · rw [← f,← second_out,swap_apply_apply]
    exact hc _ (h ⟨n+1,by omega⟩)

end
end Microstates.StageGeneration
