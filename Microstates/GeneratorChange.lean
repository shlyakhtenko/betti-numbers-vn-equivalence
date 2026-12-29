import Microstates.Kernel

/-!
# Change of generators for the regular cocycle space

Project a tuple onto the space of cocycles, then evaluate its Fox rows on words
representing the new generators. The two changes of generators intertwine the
diagonal commutant actions. Their composites are the two cocycle projections.
-/

namespace Microstates.GeneratorChange

open Complementation FreeComplements RelatorSpace Reducing
attribute [local instance] Microstates.Regular.regularAction Microstates.Regular.regularComm
  Microstates.RelatorSpace.hasProjection

noncomputable section

universe u v w
variable {G : Type u} {F : Type v} {J : Type w} [Group G]
  (q : FreeGroup F →* G) (q' : FreeGroup J →* G)

local notation "H₁" => PiLp 2 (fun _ : F => GroupHilbert G)
local notation "H₂" => PiLp 2 (fun _ : J => GroupHilbert G)
local notation "Op" => (GroupHilbert G →L[ℂ] GroupHilbert G)
local notation "Comm" => Set.centralizer (groupStarAlgebra G : Set Op)

/-- Values of a function on the chosen generating tuple. -/
def values (c : G → GroupHilbert G) : H₁ :=
  WithLp.toLp 2 fun i => c (q (FreeGroup.of i))

theorem values_mem {c : G → GroupHilbert G} (hc : IsRegularCocycle c) :
    values q c ∈ space q ↑q.ker := by
  apply (mem_iff_fox q _).mpr
  intro a ha
  rw [← Cocycle.pullback_eq_fox q (values q c).ofLp ((Regular.cocycle_iff c).mpr hc)
    (fun _ => rfl) a, MonoidHom.mem_ker.mp ha, regularCocycle_one hc]

/-- Evaluate the rows of an arbitrary family of words in the source generators. -/
def rows (words : J → FreeGroup F) : H₁ →L[ℂ] H₂ :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : J => GroupHilbert G)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j =>
      (ContinuousLinearMap.proj (⟨words j, Set.mem_univ _⟩ : (Set.univ : Set (FreeGroup F)))).comp
        (jacobian q Set.univ))

variable (words : J → FreeGroup F)

theorem rows_apply (x : H₁) (j : J) :
    rows q words x j = Cocycle.fox q x.ofLp (words j) := rfl

theorem rows_values (hw : ∀ j, q (words j) = q' (FreeGroup.of j))
    {c : G → GroupHilbert G} (hc : IsRegularCocycle c) :
    rows q words (values q c) = values q' c := by
  apply PiLp.ext
  intro j
  rw [rows_apply, ← Cocycle.pullback_eq_fox q (values q c).ofLp
    ((Regular.cocycle_iff c).mpr hc) (fun _ => rfl), hw]
  rfl

variable [Fintype F]

/-- Extend the change of generators by zero on the orthogonal complement. -/
def changeMap : H₁ →L[ℂ] H₂ :=
  (rows q words).comp (Kernel.projection q ↑q.ker)

theorem intertwine (T : Op) (hT : T ∈ Comm) (x : H₁) :
    changeMap q words (diag T x) = diag T (changeMap q words x) := by
  have ht (g : G) (y : GroupHilbert G) : T (g • y) = g • T y :=
    DFunLike.congr_fun (hT _ (leftRegularOperator_mem_groupStarAlgebra g)).symm y
  have he := commute (space q ↑q.ker)
    (fun S hS _ hz => invariant q _ S hS hz) hT x
  rw [changeMap, Kernel.projection, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, he]
  apply PiLp.ext
  intro j
  exact map_fox q T ht ((space q ↑q.ker).starProjection x).ofLp (words j)

theorem change_values (hw : ∀ j, q (words j) = q' (FreeGroup.of j))
    {c : G → GroupHilbert G} (hc : IsRegularCocycle c) :
    changeMap q words (values q c) = values q' c := by
  rw [changeMap, Kernel.projection, ContinuousLinearMap.comp_apply,
    Submodule.starProjection_eq_self_iff.mpr (values_mem q hc)]
  exact rows_values q q' words hw hc

variable [Fintype J]

/-- Evaluating on reverse words recovers the source projection. -/
theorem reverse_comp (hw : ∀ j, q (words j) = q' (FreeGroup.of j))
    (hq : Function.Surjective q) (back : F → FreeGroup J)
    (hb : ∀ i, q' (back i) = q (FreeGroup.of i)) :
    (changeMap q' back).comp (changeMap q words) = Kernel.projection q ↑q.ker := by
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨c, ⟨hc, hvals⟩, _⟩ := (mem_iff q _ hq (Subgroup.normalClosure_eq_self q.ker).symm
    _).mp ((space q ↑q.ker).starProjection_apply_mem x)
  have hv : values q c = Kernel.projection q ↑q.ker x := PiLp.ext hvals
  change changeMap q' back (rows q words (Kernel.projection q ↑q.ker x)) =
    Kernel.projection q ↑q.ker x
  rw [← hv, rows_values q q' words hw hc, change_values q' q back hb hc]

/-- The rectangular intertwining maps give both factorizations for cyclicity of the trace. -/
theorem exists_maps (hq : Function.Surjective q) (hq' : Function.Surjective q') :
    ∃ (D : H₁ →L[ℂ] H₂) (E : H₂ →L[ℂ] H₁),
      (∀ T ∈ Comm, ∀ x, D (diag T x) = diag T (D x)) ∧
      (∀ T ∈ Comm, ∀ y, E (diag T y) = diag T (E y)) ∧
      E.comp D = Kernel.projection q ↑q.ker ∧ D.comp E = Kernel.projection q' ↑q'.ker := by
  choose a ha using fun j => hq (q' (FreeGroup.of j))
  choose b hb using fun i => hq' (q (FreeGroup.of i))
  exact ⟨changeMap q a, changeMap q' b, intertwine q a, intertwine q' b,
    reverse_comp q q' a ha hq b hb, reverse_comp q' q b hb hq' a ha⟩

end

end Microstates.GeneratorChange
