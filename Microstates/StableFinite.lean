import Microstates.StableCorner
import Microstates.MinimalOrbit
import Microstates.FiniteCorner
import Microstates.Betti

/-! The finite-group case of Theorem A for the countable amplifications. -/
namespace Microstates.StableFinite
open Stabilization StableCorner
variable {G H : Type*} [Group G] [Group H]

theorem criterion : Atom G ↔ Finite G := by
  constructor
  · intro h
    obtain ⟨a,sa,ne,small⟩ := descend h
    exact MinimalOrbit.finite sa ne small
  · intro h
    letI := Fintype.ofFinite G
    obtain ⟨a,sa,ne,small⟩ := FiniteCorner.exists_scalar G
    exact lift sa ne small

theorem simultaneous (e : Equivalent G H) : Finite G ↔ Finite H := by
  obtain ⟨f⟩ := e
  rw [← criterion,← criterion]
  exact ⟨transfer f,transfer f.symm⟩

theorem betti [Group.FG G] [Group.FG H] (e : Equivalent G H) (h : Finite G ∨ Finite H) :
    Betti.betaOne G = 0 ∧ Betti.betaOne H = 0 := by
  have g := h.elim id (simultaneous e).mpr
  have k := (simultaneous e).mp g
  exact ⟨Betti.betaOne_finite,Betti.betaOne_finite⟩

end Microstates.StableFinite
