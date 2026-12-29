import Microstates.Laplacian
import Microstates.UniversalVector

/-! The universal operator bound and the family of regular cocycles in §2.
The existence proofs here take only group and presentation hypotheses. -/
namespace Microstates.KernelInequality
open Complementation FreeComplements MatrixTrace Admissible Blocks Rank
  Laplacian OneVector MatrixL2
open scoped Microstates.ProductOrder
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

variable {G F I : Type*} [Group G] [Fintype F] [Fintype I]
local notation "W" => PiLp 2 (fun _ : F => GroupHilbert G)
local notation "M" => (W →L[ℂ] W)

/-- Proposition 2.3. The bound holds in the norm-closed algebra generated
by the universal representation, and the trace constant is uniform in K. -/
theorem universal (J : Matrix I F (MonoidAlgebra ℝ G)) {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) :
    let P := (RealSupport.operator J).ker.starProjection
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℝ, 0 < K → ∃ A : M,
      InAlgebra A ∧ Kernel.RealEntries A ∧ 0 ≤ A ∧ A ≤ P ∧
      Support.projection A = P ∧ weighted (mass (coeff A)) ≤ K • generators S ∧
      tr (P - A) ≤ C / K := by
  obtain ⟨C,hc,h⟩ := UniversalVector.matrix J hS
  refine ⟨C,hc,fun K hk => ?_⟩
  obtain ⟨A,⟨ha,hr,hp,hl⟩,hs,ht,hb⟩ := h K hk
  exact ⟨A,ha,hr,hp,hl,hs,of_tests (Transfer.mass_summable (coeff A)) ht,hb⟩

variable [Infinite G] [Group.FG G] (q : FreeGroup F →* G)

/-- The same operator inequality for any of the finite tests of Remark 4.3. -/
theorem cocycles (hq : Function.Surjective q) (ht : FiniteTest.HasFiniteTest q)
    (S : Finset G) (hgen : Set.range (fun i => q (FreeGroup.of i)) = (S : Set G)) :
    ∃ (A : M) (c : F → G → GroupHilbert G),
      InAlgebra A ∧ 0 ≤ A ∧ rank A = 1 + Betti.betaOne G ∧
      (∀ j, IsRegularCocycle (c j) ∧
        (∀ i, c j (q (FreeGroup.of i)) = block A i j (groupDelta (1 : G))) ∧
        ∀ g h, (c j g h).im = 0) ∧
      weighted (CocycleEstimate.cocycleMass q c) ≤ generators S := by
  obtain ⟨A,c,ha,hp,hr,hc,h⟩ := UniversalVector.cocycles q hq ht S hgen
  refine ⟨A,c,ha,hp,hr,hc,?_⟩
  have hs : Summable (CocycleEstimate.cocycleMass q c) := by
    rw [CocycleEstimate.mass_eq q c A (fun j => (hc j).2.1)]
    exact Transfer.mass_summable _
  simpa only [one_smul] using of_tests hs (K := 1) (F := S)
    (fun ψ hψ => by rw [one_mul]; exact h ψ hψ)

/-- Corollary 2.8 for a finite presentation with the stated generators. -/
theorem of_presentation (hq : Function.Surjective q) (s : Finset (FreeGroup F))
    (hs : q.ker = Subgroup.normalClosure (s : Set _))
    (S : Finset G) (hgen : Set.range (fun i => q (FreeGroup.of i)) = (S : Set G)) :
    ∃ (A : M) (c : F → G → GroupHilbert G),
      InAlgebra A ∧ 0 ≤ A ∧ rank A = 1 + Betti.betaOne G ∧
      (∀ j, IsRegularCocycle (c j) ∧
        (∀ i, c j (q (FreeGroup.of i)) = block A i j (groupDelta (1 : G))) ∧
        ∀ g h, (c j g h).im = 0) ∧
      weighted (CocycleEstimate.cocycleMass q c) ≤ generators S :=
  cocycles q hq (FiniteTest.of_presentation q hq s hs) S hgen

end Microstates.KernelInequality
