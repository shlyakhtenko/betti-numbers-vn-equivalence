import Microstates.Kernel

/-!
# The coboundary operator for regular cocycles (§2.1)

Restriction to the generator tuple defines a continuous linear map. Reduced cohomology
uses the closure of its range inside the space of cocycles.
-/

namespace Microstates.Coboundary

open Complementation FreeComplements RelatorSpace
attribute [local instance] Microstates.Regular.regularAction

noncomputable section
variable {G F : Type*} [Group G] (q : FreeGroup F →* G)
local notation "W" => PiLp 2 (fun _ : F ↦ GroupHilbert G)
local notation "Op" => (GroupHilbert G →L[ℂ] GroupHilbert G)

/-- The regular coboundary restricted to the chosen generators. -/
def boundary : GroupHilbert G →L[ℂ] W :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : F ↦ GroupHilbert G)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦
      leftRegularOperator (q (FreeGroup.of i)) - ContinuousLinearMap.id ℂ _)

@[simp] theorem boundary_apply (x : GroupHilbert G) (i : F) :
    boundary q x i = leftRegular (q (FreeGroup.of i)) x - x := rfl

theorem injective [Infinite G] (hq : Function.Surjective q) :
    Function.Injective (boundary q) := by
  intro x y h
  exact Regular.coboundary_injective q hq (congrArg (fun z : W ↦ z.ofLp) h)

/-- Equivariance for every operator commuting with the group algebra. -/
theorem intertwine (T : Op) (hT : T ∈ Set.centralizer (groupStarAlgebra G : Set Op))
    (x : GroupHilbert G) : boundary q (T x) = Reducing.diag T (boundary q x) := by
  apply PiLp.ext
  intro i
  change leftRegular (q (FreeGroup.of i)) (T x) - T x =
    T (leftRegular (q (FreeGroup.of i)) x - x)
  rw [map_sub]
  exact congrArg (fun y ↦ y - T x)
    (DFunLike.congr_fun (hT _ (leftRegularOperator_mem_groupStarAlgebra (q (FreeGroup.of i)))) x)

theorem isRegularCocycle (x : GroupHilbert G) :
    IsRegularCocycle (fun g : G ↦ leftRegular g x - x) := by
  intro g h
  dsimp only
  rw [leftRegular_mul, map_sub]
  abel

/-- Each coboundary extends from the generators to its usual regular cocycle. -/
theorem mem_space (rels : Set (FreeGroup F)) (hq : Function.Surjective q)
    (hker : q.ker = Subgroup.normalClosure rels) (x : GroupHilbert G) :
    boundary q x ∈ space q rels := by
  apply (mem_iff q rels hq hker _).mpr
  refine ⟨fun g ↦ leftRegular g x - x, ⟨isRegularCocycle x, fun _ ↦ rfl⟩, ?_⟩
  rintro c ⟨hc, he⟩
  funext g
  obtain ⟨w, rfl⟩ := hq g
  exact (Cocycle.pullback_eq_fox q (boundary q x).ofLp ((Regular.cocycle_iff c).mpr hc)
    he w).trans (Cocycle.pullback_eq_fox q (boundary q x).ofLp
      ((Regular.cocycle_iff _).mpr (isRegularCocycle x)) (fun _ ↦ rfl) w).symm

variable [Fintype F]

/-- Closure of the coboundaries, without a closed range assumption on the operator. -/
def closureRange : Submodule ℂ W := (boundary q).range.topologicalClosure

theorem coe_closureRange : (closureRange q : Set W) = closure (Set.range (boundary q)) := rfl

theorem closed : IsClosed (closureRange q : Set W) := isClosed_closure

/-- The cocycle space also contains the closure of the coboundaries. -/
theorem subset (rels : Set (FreeGroup F)) (hq : Function.Surjective q)
    (hker : q.ker = Subgroup.normalClosure rels) :
    closureRange q ≤ space q rels := by
  refine (boundary q).range.topologicalClosure_minimal ?_ (RelatorSpace.closed q rels)
  rintro _ ⟨x, rfl⟩
  exact mem_space q rels hq hker x

/-- Being perpendicular to the coboundaries amounts to the adjoint equation. -/
theorem orthogonal :
    (closureRange q)ᗮ = (ContinuousLinearMap.adjoint (boundary q)).ker := by
  rw [closureRange, Submodule.orthogonal_closure, ContinuousLinearMap.orthogonal_range]

end

end Microstates.Coboundary
