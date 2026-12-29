import Microstates.Examples
import Microstates.Betti

namespace Microstates.Vanishing
open Complementation Examples Dimension Coboundary RelatorSpace Filter
open scoped Topology
variable {G I : Type} [Group G] [Fintype I]

theorem dense (h : Vanishes G) (q : FreeGroup I →* G) (hq : Function.Surjective q) :
    space q ↑q.ker = closureRange q := by
  refine le_antisymm ?_ (Coboundary.subset q _ hq (Subgroup.normalClosure_eq_self q.ker).symm)
  intro x hx
  obtain ⟨c,⟨hc,he⟩,_⟩ := (RelatorSpace.mem_iff q _ hq
    (Subgroup.normalClosure_eq_self q.ker).symm x).mp hx
  let f := fun i => q (FreeGroup.of i)
  choose ξ hξ using fun n : ℕ => h c hc (Set.range f) (Set.finite_range f)
    (1 / ((n : ℝ) + 1)) (by positivity)
  have ht : Tendsto (fun n => (boundary q (ξ n)).ofLp) atTop (𝓝 x.ofLp) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    change dist (boundary q (ξ n) i) (x i) ≤ _
    rw [dist_comm,dist_eq_norm,← he i,boundary_apply]
    exact (hξ n (f i) (Set.mem_range_self i)).le
  have ht' : Tendsto (fun n => boundary q (ξ n)) atTop (𝓝 x) :=
    ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : I => GroupHilbert G)).symm.continuous.tendsto
      x.ofLp).comp ht
  exact mem_closure_of_tendsto ht' (Eventually.of_forall fun n => ⟨ξ n,rfl⟩)

theorem beta [Group.FG G] (h : Vanishes G) : Betti.betaOne G = 0 := by
  obtain ⟨J,hJ,q,hq⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp
    (inferInstance : Group.FG G)
  letI := Fintype.ofFinite J
  letI := Dimension.harmonic_hasProjection q
  have he : harmonic q = ⊥ := by
    rw [harmonic,dense h q hq,Submodule.inf_orthogonal_eq_bot]
  rw [Betti.betaOne_eq q hq,firstBetti,Submodule.starProjection_inj.mpr he,
    Submodule.starProjection_bot,MatrixTrace.tr_zero]

end Microstates.Vanishing
