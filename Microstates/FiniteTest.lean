import Microstates.IntegralRows
import Microstates.RationalTest
import Microstates.CocycleEstimate

/-! The common finite test needed for the lower bound in §4.3. -/
namespace Microstates.FiniteTest

open Complementation FreeComplements RelatorSpace MatrixTrace Selection Blocks Rank
open Displacement

universe u
variable {I : Type u} {G : Type*} [Group G] [Fintype I] (q : FreeGroup I →* G)
local notation "W" => PiLp 2 (fun _ : I => GroupHilbert G)
local notation "M" => (W →L[ℂ] W)

/-- A finite family of identity words suffices to test membership in Z¹. -/
def HasFiniteTest : Prop :=
  ∃ s : Finset (FreeGroup I), ↑s ⊆ (q.ker : Set (FreeGroup I)) ∧
    ∀ x : W, x ∈ space q ↑s ↔ ∃! c : G → GroupHilbert G,
      IsRegularCocycle c ∧ ∀ i, c (q (FreeGroup.of i)) = x i

omit [Fintype I] in
theorem of_presentation (hq : Function.Surjective q) (s : Finset (FreeGroup I))
    (hs : q.ker = Subgroup.normalClosure (s : Set _)) : HasFiniteTest q := by
  refine ⟨s, ?_, mem_iff q _ hq hs⟩
  rw [hs]
  exact Subgroup.subset_normalClosure

omit [Fintype I] in
theorem of_rational (hq : Function.Surjective q) (h : RationalTest.FinitelyGenerated q) :
    HasFiniteTest q := RationalTest.finite_relators q hq h

theorem of_discrete (hq : Function.Surjective q) {m : ℕ}
    (hm : 0 < m) (hd : IntegralRows.Discrete G I m) :
    HasFiniteTest q := IntegralRows.finite_relators q hq hm hd

theorem matrix_kernel (hq : Function.Surjective q) (h : HasFiniteTest q) :
    ∃ (J : Type u) (_ : Fintype J) (A : Matrix J I (MonoidAlgebra ℤ G)),
      (IntegralRows.operator A).ker = space q ↑q.ker := by
  obtain ⟨s,_,ht⟩ := h
  obtain ⟨A,hA⟩ := IntegralRows.matrix_for q s
  refine ⟨↥s, inferInstance, A, hA.trans ?_⟩
  ext x
  exact (ht x).trans (mem_iff q _ hq (Subgroup.normalClosure_eq_self q.ker).symm x).symm

attribute [local instance] Microstates.IntegralRows.hasProjection

/-- The outstanding intersection estimates are needed only for finite integral matrices
to obtain the lower-bound cocycles. -/
theorem of_matrix_estimates [Infinite G] [Group.FG G]
    (hq : Function.Surjective q) (ht : HasFiniteTest q)
    (F : Finset G) (hgen : Set.range (fun i => q (FreeGroup.of i)) = (F : Set G))
    (hin : ∀ (J : Type u) [Fintype J] (A : Matrix J I (MonoidAlgebra ℤ G)),
      ∃ (Y : Finset G) (r : ℝ), 0 ≤ r ∧
        Estimates (IntegralRows.operator A).ker.starProjection Y r) :
    ∃ (A : M) (c : I → G → GroupHilbert G),
      InAlgebra A ∧ 0 ≤ A ∧ rank A = 1 + Betti.betaOne G ∧
      (∀ j, IsRegularCocycle (c j) ∧
        (∀ i, c j (q (FreeGroup.of i)) = block A i j (groupDelta (1 : G))) ∧
        ∀ g h, (c j g h).im = 0) ∧
      ∀ ψ : G → ℝ, IsTest ψ → (∑' h, ψ h * CocycleEstimate.cocycleMass q c h) ≤ ∑ g ∈ F, ψ g := by
  obtain ⟨J,hJ,A,he⟩ := matrix_kernel q hq ht
  obtain ⟨Y,r,hr,h⟩ := hin J A
  apply CocycleEstimate.of_estimates q _ hq (Subgroup.normalClosure_eq_self q.ker).symm
    F hgen (Y := Y) hr
  simpa only [he, Kernel.projection] using h

end Microstates.FiniteTest
