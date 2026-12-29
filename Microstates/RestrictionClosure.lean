import Microstates.RestrictionBoundary

namespace Microstates.RestrictionClosure
open Complementation FreeComplements FiniteRestriction Coboundary MatrixTrace Filter
open scoped Topology Classical
noncomputable section
attribute [local instance] Dimension.boundary_hasProjection
variable {G F : Type} [Group G] [Fintype F] (y : F → G)
local notation "H" => GroupHilbert G
local notation "V" => PiLp 2 (fun _ : F => H)

theorem upper (h : ∀ᶠ n : ℕ in atTop,
    tr (space y).topologicalClosure.starProjection ≤ 1 + 6 * ((2 : ℝ)^n)⁻¹) :
    tr (space y).topologicalClosure.starProjection ≤ 1 := by
  have ht : Tendsto (fun n : ℕ => 1 + 6 * ((2 : ℝ)^n)⁻¹) atTop (𝓝 1) := by
    simpa [one_div,inv_pow] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        one_half_lt_one).const_mul 6).const_add 1
  exact ge_of_tendsto ht h

theorem contained (h : tr (space y).topologicalClosure.starProjection ≤ 1) :
    space y ≤ closureRange (FreeGroup.lift y) := by
  let q := FreeGroup.lift y
  have eq (z : H) (i : F) : boundary q z i = leftRegular (y i) z - z := by
    unfold q
    rw [boundary_apply,FreeGroup.lift_apply_of]
  rcases finite_or_infinite q.range with hf | hi
  · letI := Fintype.ofFinite q.range
    rintro _ ⟨c,hc,rfl⟩
    apply Submodule.le_topologicalClosure
    refine ⟨StageCocycle.primitive q.range c,?_⟩
    apply PiLp.ext
    intro i
    change boundary q _ i = c (y i)
    rw [eq]
    exact (StageCocycle.inner q.range hc ⟨y i,FreeGroup.of i,FreeGroup.lift_apply_of⟩).symm
  · letI := hi
    have sub : (boundary q).range ≤ space y := by
      rintro _ ⟨z,rfl⟩
      exact ⟨_,Coboundary.isRegularCocycle z,PiLp.ext fun i => (eq z i).symm⟩
    have le : (closureRange q).starProjection ≤ (space y).topologicalClosure.starProjection :=
      Submodule.starProjection_le_starProjection_iff.mpr (Submodule.topologicalClosure_mono sub)
    obtain ⟨hm,ht⟩ := RestrictionBoundary.dimension q
    have same := eq_of_le_of_tr_eq hm (algebra y) le
      (le_antisymm (tr_mono le) (h.trans_eq ht.symm))
    exact (Submodule.le_topologicalClosure _).trans
      (Submodule.starProjection_le_starProjection_iff.mp same.ge)

theorem approximate (h : tr (space y).topologicalClosure.starProjection ≤ 1)
    (c : G → H) (hc : IsRegularCocycle c) {ε : ℝ} (he : 0 < ε) :
    ∃ z : H, ∀ i, ‖c (y i) - (leftRegular (y i) z - z)‖ < ε := by
  have hm : values y c ∈ closureRange (FreeGroup.lift y) := contained y h ⟨c,hc,rfl⟩
  change values y c ∈ closure (Set.range (boundary (FreeGroup.lift y))) at hm
  obtain ⟨_,⟨z,rfl⟩,hz⟩ := Metric.mem_closure_iff.mp hm ε he
  rw [dist_eq_norm] at hz
  refine ⟨z,fun i => ?_⟩
  have hi := (PiLp.norm_apply_le _ i).trans_lt hz
  change ‖c (y i) - boundary (FreeGroup.lift y) z i‖ < ε at hi
  rwa [boundary_apply,FreeGroup.lift_apply_of] at hi

end
end Microstates.RestrictionClosure
