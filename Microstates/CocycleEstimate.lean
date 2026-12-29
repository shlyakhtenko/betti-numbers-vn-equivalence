import Microstates.Rank
import Microstates.Betti
import Microstates.FullSupport

/-! Converting the matrix supplied by Proposition 2.3 into the family of
Corollary 2.8. The construction of the one-vector witnesses is still an input. -/
namespace Microstates.CocycleEstimate

open Complementation FreeComplements Blocks Kernel Columns MatrixTrace MatrixL2
  Selection Admissible OneVector Displacement Dimension Rank

variable {I G : Type*} [Fintype I] [Group G]
local notation "W" => PiLp 2 (fun _ : I => GroupHilbert G)
local notation "M" => (W →L[ℂ] W)

noncomputable def cocycleMass (q : FreeGroup I →* G) (c : I → G → GroupHilbert G) (h : G) : ℝ :=
  ∑ i, ∑ j, ‖c j (q (FreeGroup.of i)) h‖ ^ 2

theorem mass_eq (q : FreeGroup I →* G) (c : I → G → GroupHilbert G) (A : M)
    (hc : ∀ j i, c j (q (FreeGroup.of i)) = block A i j (groupDelta (1 : G))) :
    cocycleMass q c = mass (coeff A) := by
  funext h
  rw [mass_coeff]
  simp only [cocycleMass, hc]

variable [Infinite G] [Group.FG G]

/-- The estimate is quantified over all squared displacements.
The generator tuple is indexed by I and F is its image in G. -/
theorem of_estimates (q : FreeGroup I →* G) (rels : Set (FreeGroup I))
    (hq : Function.Surjective q) (hker : q.ker = Subgroup.normalClosure rels)
    (F : Finset G) (hgen : Set.range (fun i => q (FreeGroup.of i)) = (F : Set G))
    {Y : Finset G} {r : ℝ} (hr : 0 ≤ r) (hin : Estimates (projection q rels) Y r) :
    ∃ (A : M) (c : I → G → GroupHilbert G),
      InAlgebra A ∧ 0 ≤ A ∧ rank A = 1 + Betti.betaOne G ∧
      (∀ j, IsRegularCocycle (c j) ∧
        (∀ i, c j (q (FreeGroup.of i)) = block A i j (groupDelta (1 : G))) ∧
        ∀ g h, (c j g h).im = 0) ∧
      ∀ ψ : G → ℝ, IsTest ψ → (∑' h, ψ h * cocycleMass q c h) ≤ ∑ g ∈ F, ψ g := by
  have hF : Subgroup.closure (F : Set G) = ⊤ := by
    apply top_unique
    intro g hg
    clear hg
    obtain ⟨w, rfl⟩ := hq g
    induction w using FreeGroup.induction_on with
    | C1 => rw [map_one]; exact Subgroup.one_mem _
    | of i => exact Subgroup.subset_closure (hgen ▸ Set.mem_range_self i)
    | inv_of i ih => rw [map_inv]; exact Subgroup.inv_mem _ ih
    | mul a b ha hb => rw [map_mul]; exact Subgroup.mul_mem _ ha hb
  obtain ⟨A, hA, hs, hu, _⟩ := FullSupport.from_estimates _ (projection_isStar q rels)
    (projection_mem q rels) (projection_real q rels) hF hr hin zero_lt_one
  obtain ⟨c,hc⟩ := columns q rels hq hker A hA.2.1 hA.2.2.1 hA.2.2.2
  rw [Betti.betaOne_eq q hq]
  refine ⟨A,c,hA.1,hA.2.2.1,rank_eq q rels hq hker hs,hc,?_⟩
  intro ψ hψ
  rw [mass_eq q c A (fun j => (hc j).2.1)]
  simpa only [one_mul] using hu ψ hψ

end Microstates.CocycleEstimate
