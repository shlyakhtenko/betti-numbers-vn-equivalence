import Microstates.CutSelection
import Microstates.RealSupport
import Microstates.FiniteTest

/-! The vector inequality for a matrix over the real group ring and the
full-rank family of cocycles, also under the finite-test hypothesis. -/
namespace Microstates.UniversalVector
open Complementation FreeComplements MatrixTrace Selection Admissible Blocks Rank
  Displacement WordBound
universe u
variable {G I : Type*} [Group G] [Fintype I] {F : Type u} [Fintype F]
local notation "W" => PiLp 2 (fun _ : F => GroupHilbert G)
local notation "M" => (W →L[ℂ] W)

/-- The choice of the trace constant precedes the choice of K. -/
theorem matrix (J : Matrix I F (MonoidAlgebra ℝ G)) {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) :
    let P := (RealSupport.operator J).ker.starProjection
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℝ, 0 < K → ∃ A ∈ matrices P,
      Support.projection A = P ∧ Universal A S K ∧ tr (P - A) ≤ C / K := by
  obtain ⟨Y, hs⟩ := RealSupport.finite_support J
  let P := (RealSupport.operator J).ker.starProjection
  have hp : IsStarProjection P := isStarProjection_starProjection
  have hc := constant_pos S Y (tr_nonneg hp.one_sub.nonneg)
  exact ⟨2 * constant S Y (tr (1 - P)) ^ 2, by positivity, fun _ hk =>
    CutSelection.universal _ (RealSupport.equivariant J) (RealSupport.realEntries J) Y hs hS hk⟩

attribute [local instance] Microstates.IntegralRows.hasProjection

theorem integral [Countable G] (J : Matrix I F (MonoidAlgebra ℤ G)) :
    ∃ (Y : Finset G) (r : ℝ), 0 ≤ r ∧ Estimates (IntegralRows.operator J).ker.starProjection Y r := by
  let B := J.map (MonoidAlgebra.mapRingHom G (algebraMap ℤ ℝ))
  obtain ⟨Y, hs⟩ := RealSupport.finite_support B
  have hp : IsStarProjection (RealSupport.operator B).ker.starProjection := isStarProjection_starProjection
  have h := CutSelection.estimates _ (RealSupport.equivariant B) (RealSupport.realEntries B) Y hs
  simp only [B, RealSupport.ker_cast] at h hp
  exact ⟨Y, _, tr_nonneg hp.one_sub.nonneg, h⟩

variable [Infinite G] [Group.FG G] (q : FreeGroup F →* G)

/-- The finite test of Remark 4.3 suffices. -/
theorem cocycles (hq : Function.Surjective q) (ht : FiniteTest.HasFiniteTest q)
    (S : Finset G) (hgen : Set.range (fun i => q (FreeGroup.of i)) = (S : Set G)) :
    ∃ (A : M) (c : F → G → GroupHilbert G),
      InAlgebra A ∧ 0 ≤ A ∧ rank A = 1 + Betti.betaOne G ∧
      (∀ j, IsRegularCocycle (c j) ∧
        (∀ i, c j (q (FreeGroup.of i)) = block A i j (groupDelta (1 : G))) ∧
        ∀ g h, (c j g h).im = 0) ∧
      ∀ ψ : G → ℝ, IsTest ψ → (∑' h, ψ h * CocycleEstimate.cocycleMass q c h) ≤ ∑ g ∈ S, ψ g := by
  haveI : Countable (FreeGroup F) := by unfold FreeGroup; infer_instance
  haveI : Countable G := hq.countable
  exact FiniteTest.of_matrix_estimates q hq ht S hgen (fun _ _ J => integral J)

/-- Corollary 2.8 in the form needed for the two Jones projections. -/
theorem of_presentation (hq : Function.Surjective q) (s : Finset (FreeGroup F))
    (hs : q.ker = Subgroup.normalClosure (s : Set _))
    (S : Finset G) (hgen : Set.range (fun i => q (FreeGroup.of i)) = (S : Set G)) :
    ∃ (A : M) (c : F → G → GroupHilbert G),
      InAlgebra A ∧ 0 ≤ A ∧ rank A = 1 + Betti.betaOne G ∧
      (∀ j, IsRegularCocycle (c j) ∧
        (∀ i, c j (q (FreeGroup.of i)) = block A i j (groupDelta (1 : G))) ∧
        ∀ g h, (c j g h).im = 0) ∧
      ∀ ψ : G → ℝ, IsTest ψ → (∑' h, ψ h * CocycleEstimate.cocycleMass q c h) ≤ ∑ g ∈ S, ψ g :=
  cocycles q hq (FiniteTest.of_presentation q hq s hs) S hgen

end Microstates.UniversalVector
