import Microstates.RestrictionClosure
import Microstates.Examples

namespace Microstates.RestrictionBetti
open Complementation FreeComplements FiniteRestriction Coboundary MatrixTrace Examples
  Filter Reducing
open scoped Topology ENNReal Classical
noncomputable section
attribute [local instance] Dimension.boundary_hasProjection
variable {G F : Type} [Group G] [Fintype F] (q : FreeGroup F →* G)
local notation "V" => PiLp 2 (fun _ : F => GroupHilbert G)

def tuple (i : F) := q (FreeGroup.of i)

def localRank : ℝ≥0∞ :=
  ENNReal.ofReal (tr (space (tuple q)).topologicalClosure.starProjection -
    tr (closureRange q).starProjection)

/-- Dimension of reduced regular cohomology tested on finite tuples.
Only restrictions of global cocycles enter the numerator. -/
def beta (G : Type) [Group G] : ℝ≥0∞ :=
  ⨆ (I : Type) (_ : Fintype I) (f : FreeGroup I →* G), localRank f

theorem le : localRank q ≤ beta G :=
  le_iSup_of_le F (le_iSup_of_le (inferInstance : Fintype F) (le_iSup_of_le q le_rfl))

theorem sub : closureRange q ≤ (space (tuple q)).topologicalClosure := by
  apply Submodule.topologicalClosure_mono
  rintro _ ⟨z,rfl⟩
  exact ⟨_,Coboundary.isRegularCocycle z,rfl⟩

theorem zero_iff : localRank q = 0 ↔ space (tuple q) ≤ closureRange q := by
  rw [localRank,ENNReal.ofReal_eq_zero,sub_nonpos]
  have h := Submodule.starProjection_le_starProjection_iff.mpr (sub q)
  constructor
  · intro ht
    have hb : InAlgebra (closureRange q).starProjection := by
      apply Reducing.block_mem
      intro T hT x hx
      change x ∈ closure (Set.range (boundary q)) at hx
      change diag T x ∈ closure (Set.range (boundary q))
      apply map_mem_closure (Rectangular.continuous_diag T) hx
      rintro _ ⟨z,rfl⟩
      exact ⟨_,intertwine q T hT z⟩
    have eq := eq_of_le_of_tr_eq hb (algebra _) h (le_antisymm (tr_mono h) ht)
    exact (Submodule.le_topologicalClosure _).trans
      (Submodule.starProjection_le_starProjection_iff.mp eq.ge)
  · intro hs
    exact tr_mono (Submodule.starProjection_le_starProjection_iff.mpr
      ((space _).topologicalClosure_minimal hs (Coboundary.closed q)))

theorem zero (h : Vanishes G) : localRank q = 0 := by
  rw [zero_iff]
  rintro _ ⟨c,hc,rfl⟩
  choose ξ hξ using fun n : ℕ => h c hc (Set.range (tuple q)) (Set.finite_range _)
    (1 / ((n : ℝ) + 1)) (by positivity)
  have ht : Tendsto (fun n => (boundary q (ξ n)).ofLp) atTop
      (𝓝 (values (tuple q) c).ofLp) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    change dist (boundary q (ξ n) i) (c (tuple q i)) ≤ _
    rw [dist_comm,dist_eq_norm]
    exact (hξ n _ (Set.mem_range_self i)).le
  have ht' : Tendsto (fun n => boundary q (ξ n)) atTop (𝓝 (values (tuple q) c)) :=
    ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : F => GroupHilbert G)).symm.continuous.tendsto
      _).comp ht
  exact mem_closure_of_tendsto ht' (Eventually.of_forall fun n => ⟨ξ n,rfl⟩)

theorem vanishing : beta G = 0 ↔ Vanishes G := by
  constructor
  · intro hz c hc s hs ε he
    letI := hs.fintype
    let q := FreeGroup.lift (fun i : s => i.val)
    have h := (zero_iff q).mp (le_antisymm ((le q).trans_eq hz) bot_le)
    have hm : values (tuple q) c ∈ closureRange q := h ⟨c,hc,rfl⟩
    change values (tuple q) c ∈ closure (Set.range (boundary q)) at hm
    obtain ⟨_,⟨z,rfl⟩,hε⟩ := Metric.mem_closure_iff.mp hm ε he
    rw [dist_eq_norm] at hε
    refine ⟨z,fun g hg => ?_⟩
    have hi := (PiLp.norm_apply_le _ (⟨g,hg⟩ : s)).trans_lt hε
    change ‖c (tuple q ⟨g,hg⟩) - boundary q z ⟨g,hg⟩‖ < ε at hi
    simpa only [tuple,boundary_apply,q,FreeGroup.lift_apply_of] using hi
  · intro h
    exact le_antisymm (iSup_le fun I => iSup_le fun _ => iSup_le fun f => (zero f h).le) bot_le

end
end Microstates.RestrictionBetti
