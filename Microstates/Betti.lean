import Microstates.Dimension
import Microstates.Rectangular
import Microstates.GeneratorChange
import Microstates.FiniteBetti
import Mathlib.GroupTheory.Finiteness

/-! Independence of the generating tuple and a group-level first ℓ²-Betti number.
The two rectangular changes of generators are mutually inverse on cocycles.
Cyclicity compares the traces before taking the reduced quotient. -/
namespace Microstates.Betti

open Dimension MatrixTrace Kernel

variable {G F J : Type*} [Group G] [Fintype F] [Fintype J]

theorem trace_independent (q : FreeGroup F →* G) (q' : FreeGroup J →* G)
    (hq : Function.Surjective q) (hq' : Function.Surjective q') :
    tr (projection q ↑q.ker) = tr (projection q' ↑q'.ker) := by
  obtain ⟨D,E,hD,hE,hED,hDE⟩ := GeneratorChange.exists_maps q q' hq hq'
  rw [← hED, ← hDE]
  exact Rectangular.trace_comp_comm E D hE hD

theorem independent (q : FreeGroup F →* G) (q' : FreeGroup J →* G)
    (hq : Function.Surjective q) (hq' : Function.Surjective q') :
    firstBetti q = firstBetti q' := by
  rcases finite_or_infinite G with hf | hi
  · rw [FiniteBetti.vanishes q hq, FiniteBetti.vanishes q' hq']
  · have h := trace_independent q q' hq hq'
    rw [dimension q _ hq (Subgroup.normalClosure_eq_self q.ker).symm,
      dimension q' _ hq' (Subgroup.normalClosure_eq_self q'.ker).symm] at h
    exact add_left_cancel h

variable (G) [Group.FG G]

theorem exists_value :
    ∃ b : ℝ, ∀ (I : Type) [Fintype I] (q : FreeGroup I →* G),
      Function.Surjective q → firstBetti q = b := by
  obtain ⟨I,hI,q,hq⟩ := (Group.fg_iff_exists_freeGroup_hom_surjective_finite).mp
    (inferInstance : Group.FG G)
  letI := Fintype.ofFinite I
  exact ⟨firstBetti q, fun _ _ q' hq' => independent q' q hq' hq⟩

/-- The von Neumann dimension of the reduced first regular cohomology of G. -/
noncomputable def betaOne : ℝ := (exists_value G).choose

variable {G}

theorem betaOne_eq (q : FreeGroup F →* G) (hq : Function.Surjective q) :
    betaOne G = firstBetti q := by
  obtain ⟨J,hJ,q',hq'⟩ := (Group.fg_iff_exists_freeGroup_hom_surjective_finite).mp
    (inferInstance : Group.FG G)
  letI := Fintype.ofFinite J
  exact ((exists_value G).choose_spec J q' hq').symm.trans (independent q' q hq' hq)

theorem betaOne_finite [Finite G] : betaOne G = 0 := by
  obtain ⟨J,hJ,q',hq'⟩ := (Group.fg_iff_exists_freeGroup_hom_surjective_finite).mp
    (inferInstance : Group.FG G)
  letI := Fintype.ofFinite J
  rw [betaOne_eq q' hq', FiniteBetti.vanishes q' hq']

theorem trace_formula [Infinite G] (q : FreeGroup F →* G) (rels : Set (FreeGroup F))
    (hq : Function.Surjective q) (hker : q.ker = Subgroup.normalClosure rels) :
    tr (projection q rels) = 1 + betaOne G := by
  rw [betaOne_eq q hq, dimension q rels hq hker]

end Microstates.Betti
