import Microstates.LimitModels
import Mathlib.GroupTheory.Finiteness

/-! The two choices of connecting maps in the proof of Theorem 5.1. -/
namespace Microstates.LimitStages
open LimitModels Function
universe u
variable {G : ℕ → Type u} [∀ i, Group (G i)]
    (ρ : ∀ i j, i ≤ j → G i →* G j) [DirectedSystem G (ρ · · ·)]

theorem next (n : ℕ) (x : G n) :
    stage ρ (n+1) (ρ n (n+1) (Nat.le_succ n) x) = stage ρ n x :=
  (DirectLimit.eq_of_le (f := ρ) ⟨n,x⟩ _ (Nat.le_succ n)).symm

theorem quotient (h : ∀ n, Surjective (ρ n (n+1) (Nat.le_succ n))) :
    Surjective (stage ρ 0) := by
  intro x
  refine DirectLimit.induction ρ ?_ x
  intro i g
  change ∃ y, stage ρ 0 y = stage ρ i g
  induction i with
  | zero => exact ⟨g,rfl⟩
  | succ i ih =>
    obtain ⟨z,rfl⟩ := h i g
    rw [next]
    exact ih z

theorem fg [Group.FG (G 0)] (h : ∀ n, Surjective (ρ n (n+1) (Nat.le_succ n))) :
    Group.FG (DirectLimit G ρ) := Group.fg_of_surjective (quotient ρ h)

theorem embedding (h : ∀ n, Injective (ρ n (n+1) (Nat.le_succ n))) (n : ℕ) :
    Injective (stage ρ n) := by
  intro x y he
  obtain ⟨k,hk,_,e⟩ := Quotient.exact he
  change n ≤ k at hk
  change ρ n k hk x = ρ n k hk y at e
  suffices ∀ m (hm : n ≤ m), Injective (ρ n m hm) from this k hk e
  intro m hm
  induction hm with
  | refl =>
    intro a b hab
    simpa only [DirectedSystem.map_self' ρ] using hab
  | @step m hm ih =>
    intro a b hab
    apply ih
    apply h m
    rwa [DirectedSystem.map_map' ρ, DirectedSystem.map_map' ρ]

theorem strict (h : ∀ n, Injective (ρ n (n+1) (Nat.le_succ n)))
    (p : ∀ n, ¬ Surjective (ρ n (n+1) (Nat.le_succ n))) :
    StrictMono fun n => (stage ρ n).range := by
  apply strictMono_nat_of_lt_succ
  intro n
  constructor
  · rintro _ ⟨x,rfl⟩
    exact ⟨_,next ρ n x⟩
  · intro hle
    apply p n
    intro x
    obtain ⟨y,hy⟩ := hle (show stage ρ (n+1) x ∈ (stage ρ (n+1)).range from ⟨x,rfl⟩)
    exact ⟨y,embedding ρ h _ ((next ρ n y).trans hy)⟩

theorem union : (⋃ n, ((stage ρ n).range : Set (DirectLimit G ρ))) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  refine DirectLimit.induction ρ ?_ x
  intro n y
  exact Set.mem_iUnion.mpr ⟨n,y,rfl⟩

end Microstates.LimitStages
