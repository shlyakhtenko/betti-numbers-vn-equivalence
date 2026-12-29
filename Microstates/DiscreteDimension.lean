import Microstates.Columns
import Microstates.FiniteRelations

/-!
# Discrete kernel dimensions in Remark 4.3(2)

Minimize the scaled trace among the finite subsystems of the given relators.
Adjoining any one relator then leaves the kernel unchanged by faithfulness of
the matrix trace. No countability or continuity of the trace is needed.
-/

namespace Microstates.DiscreteDimension

open Complementation FreeComplements RelatorSpace Kernel MatrixTrace
attribute [local instance] Microstates.RelatorSpace.hasProjection

variable {F G : Type*} [Group G] (q : FreeGroup F →* G)

theorem space_antitone : Antitone (space q) := by
  intro s t h x hx
  exact (mem_iff_fox q s).mpr fun w hw => (mem_iff_fox q t).mp hx w (h hw)

variable [Fintype F]

/-- Strict decrease of a relator kernel entails strict decrease of its dimension. -/
theorem strict_trace {s t : Set (FreeGroup F)} (h : space q t < space q s) :
    tr (projection q t) < tr (projection q s) := by
  have hp : projection q t ≤ projection q s :=
    Submodule.starProjection_le_starProjection_iff.mpr h.le
  refine lt_of_le_of_ne (tr_mono hp) fun heq => h.ne ?_
  exact Submodule.starProjection_inj.mp
    (eq_of_le_of_tr_eq (Columns.projection_mem q t) (Columns.projection_mem q s) hp heq)

variable (rels : Set (FreeGroup F)) {m : ℕ} (hm : 0 < m)
  (hdisc : ∀ s : Finset (FreeGroup F), ↑s ⊆ rels →
    ∃ n : ℕ, (m : ℝ) * tr (projection q ↑s) = n)

include hm hdisc

/-- Only traces for finite subsets of the chosen family of relators are required. -/
theorem finite_kernel :
    ∃ s : Finset (FreeGroup F), ↑s ⊆ rels ∧ space q ↑s = space q rels := by
  classical
  have hex : ∃ n : ℕ, ∃ s : Finset (FreeGroup F), ↑s ⊆ rels ∧
      (m : ℝ) * tr (projection q ↑s) = n := by
    obtain ⟨n, hn⟩ := hdisc ∅ (by simp)
    exact ⟨n, ∅, by simp, hn⟩
  obtain ⟨s, hs, hmin⟩ := Nat.find_spec hex
  refine ⟨s, hs, le_antisymm ?_ (space_antitone q hs)⟩
  intro x hx
  apply (mem_iff_fox q rels).mpr
  intro w hw
  let t := insert w s
  have ht : (↑t : Set (FreeGroup F)) ⊆ rels := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hw
    · exact hs hv
  obtain ⟨n, hn⟩ := hdisc t ht
  have hle : tr (projection q ↑s) ≤ tr (projection q ↑t) := by
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < m by exact_mod_cast hm)
    rw [hmin, hn]
    exact_mod_cast Nat.find_min' hex (m := n) ⟨t, ht, hn⟩
  have hsub : space q ↑t ≤ space q ↑s :=
    space_antitone q fun _ hv => Finset.mem_insert_of_mem hv
  have heq : space q ↑t = space q ↑s :=
    hsub.eq_of_not_lt fun hlt => (not_lt_of_ge hle) (strict_trace q hlt)
  exact (mem_iff_fox q ↑t).mp (heq.symm ▸ hx) w (Finset.mem_insert_self _ _)

/-- For a presentation the finite subsystem detects precisely the tuples that
extend to regular cocycles, as in (2.2). -/
theorem finite_cocycles (hq : Function.Surjective q) (hker : q.ker = Subgroup.normalClosure rels) :
    ∃ s : Finset (FreeGroup F), ↑s ⊆ rels ∧ ∀ x : PiLp 2 (fun _ : F => GroupHilbert G),
      x ∈ space q ↑s ↔ ∃! c : G → GroupHilbert G,
        IsRegularCocycle c ∧ ∀ i, c (q (FreeGroup.of i)) = x i := by
  obtain ⟨s, hs, heq⟩ := finite_kernel q rels hm hdisc
  refine ⟨s, hs, fun x => ?_⟩
  rw [heq]
  exact mem_iff q rels hq hker x

end Microstates.DiscreteDimension
