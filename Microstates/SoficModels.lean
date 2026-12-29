import Microstates.Sofic

namespace Microstates.SoficModels
open Equiv
variable {G : Type} [Group G] {N : ℕ}

structure Good (s : Set G) (δ : ℝ) (p : G → Perm (Fin N)) : Prop where
  unit : p 1 = 1
  mul : ∀ x ∈ s, ∀ y ∈ s,
    (Nat.card {i // p (x*y) i ≠ p x (p y i)} : ℝ) < δ * N
  fixed : ∀ x ∈ s, x ≠ 1 →
    (Nat.card {i // p x i = i} : ℝ) < δ * N

theorem copies {X : Type} {k : ℕ} (hk : 0 < k) (e : X × Fin k ≃ Fin N)
    (r : X → Prop) (t : Fin N → Prop) (h : ∀ i j, r i ↔ t (e (i,j)))
    {δ : ℝ} (hr : (Nat.card {i // r i} : ℝ) < δ * Nat.card X) :
    (Nat.card {i // t i} : ℝ) < δ * N := by
  let a : {i // r i} × Fin k ≃ {z : X × Fin k // r z.1} :=
    ⟨fun z => ⟨(z.1.1,z.2),z.1.2⟩, fun z => (⟨z.1.1,z.2⟩,z.1.2),
      fun _ => rfl, fun _ => rfl⟩
  have hc := Nat.card_congr (a.trans (e.subtypeEquiv (fun z => h z.1 z.2)))
  have hn := Nat.card_congr e
  rw [Nat.card_prod, Nat.card_fin] at hc
  rw [Nat.card_prod, Nat.card_fin, Nat.card_fin] at hn
  rw [← hc, ← hn, Nat.cast_mul, Nat.cast_mul, ← mul_assoc]
  exact mul_lt_mul_of_pos_right hr (by exact_mod_cast hk)

theorem arbitrarily_large (hG : Sofic.IsSofic G) (s : Set G) (hs : s.Finite)
    {δ : ℝ} (hd : 0 < δ) (k : ℕ) :
    ∃ N : ℕ, k < N ∧ ∃ p : G → Perm (Fin N), Good s δ p := by
  obtain ⟨X,hX,hne,p,h1,hm,hf⟩ := hG _ (hs.insert 1) δ hd
  let e := Finite.equivFin (X × Fin (k+1))
  let q (x : G) := e.permCongr ((p x).prodCongr (Equiv.refl (Fin (k+1))))
  have ev (x : G) (i : X) (j : Fin (k+1)) : q x (e (i,j)) = e (p x i,j) := by
    simp [q, Equiv.permCongr_apply]
  refine ⟨_,?_,q,?_,?_,?_⟩
  · rw [Nat.card_prod, Nat.card_fin]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_left _ Nat.card_pos)
  · ext z
    obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective z
    rw [ev,h1]; rfl
  · intro x hx y hy
    apply copies (Nat.succ_pos _) e _ _ _ (hm x (Set.mem_insert_of_mem _ hx)
      y (Set.mem_insert_of_mem _ hy))
    intro i j
    simp only [ev, ne_eq, e.injective.eq_iff, Prod.mk.injEq, and_true]
  · intro x hx hx1
    apply copies (Nat.succ_pos _) e _ _ _ (hf x (Set.mem_insert_of_mem _ hx)
      1 (Set.mem_insert _ _) hx1)
    intro i j
    simp only [ev, h1, Perm.one_apply, e.injective.eq_iff, Prod.mk.injEq, and_true]

end Microstates.SoficModels
