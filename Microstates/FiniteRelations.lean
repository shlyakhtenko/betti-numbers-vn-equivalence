import Microstates.Cocycle

/-! Section 4.3(2). Choose a finite subsystem of minimum scaled dimension.
This avoids both enumerating the relations and taking limits of projections. -/
namespace Microstates.FiniteRelations
open Microstates.Cocycle groupCohomology

variable {F G E : Type*} [Group G] [AddCommGroup E] [DistribMulAction G E]

def solutions (q : FreeGroup F →* G) (s : Finset (FreeGroup F)) : Set (F → E) :=
  {ξ | ∀ w ∈ s, fox q ξ w = 0}

/-- In the regular case the intended rank is m times the von Neumann dimension
of the simultaneous kernel. Strict decrease on strict inclusions is enough. -/
theorem finite_criterion (q : FreeGroup F →* G) (hq : Function.Surjective q)
    (rels : Set (FreeGroup F)) (hker : q.ker = Subgroup.normalClosure rels)
    (rank : Finset (FreeGroup F) → ℕ)
    (hstrict : ∀ s t : Finset (FreeGroup F), ↑s ⊆ rels → ↑t ⊆ rels →
      solutions (E := E) q s ⊂ solutions q t → rank s < rank t) :
    ∃ s : Finset (FreeGroup F), ↑s ⊆ rels ∧ ∀ ξ : F → E,
      (∀ w ∈ s, fox q ξ w = 0) ↔
      ∃! b : G → E, IsCocycle₁ b ∧ ∀ i, b (q (FreeGroup.of i)) = ξ i := by
  classical
  have hex : ∃ n, ∃ s : Finset (FreeGroup F), ↑s ⊆ rels ∧ rank s = n :=
    ⟨rank ∅, ∅, by simp, rfl⟩
  obtain ⟨s, hs, hmin⟩ := Nat.find_spec hex
  refine ⟨s, hs, fun ξ => ?_⟩
  rw [extends_iff q ξ hq rels hker]
  refine ⟨?_, fun h w hw => h w (hs hw)⟩
  intro h w hw
  let t := insert w s
  have ht : (↑t : Set (FreeGroup F)) ⊆ rels := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hw
    · exact hs hv
  have hl : rank s ≤ rank t := hmin ▸ Nat.find_min' hex ⟨t, ht, rfl⟩
  have sub : solutions (E := E) q t ⊆ solutions q s :=
    fun _ hy v hv => hy v (Finset.mem_insert_of_mem hv)
  have eq : solutions (E := E) q s ⊆ solutions q t := by
    by_contra hne
    exact (not_lt_of_ge hl) (hstrict t s ht hs ⟨sub, hne⟩)
  exact eq (show ξ ∈ solutions q s from h) w (Finset.mem_insert_self _ _)

end Microstates.FiniteRelations
