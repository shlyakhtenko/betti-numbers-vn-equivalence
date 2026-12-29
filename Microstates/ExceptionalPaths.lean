import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.SpecificLimits.Basic

namespace Microstates.ExceptionalPaths
open MeasureTheory Filter Topology
open scoped ENNReal

variable {Ω G J : Type*} [MeasurableSpace Ω] [Countable G] [Countable J]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (shape : G → Ω → J)
    (hm : ∀ g j, MeasurableSet {ω | shape g ω = j})

include hm in
theorem select {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ good : G → Finset J,
      (∑' p : (g : G) × {j // j ∉ good g}, μ {ω | shape p.1 ω = p.2.val}) < ε := by
  classical
  obtain ⟨δ,hδ,hs⟩ := ENNReal.exists_pos_sum_of_countable hε G
  have aux (g : G) : ∃ s : Finset J,
      (∑' j : {j // j ∉ s}, μ {ω | shape g ω = j.val}) < δ g := by
    have hfin : (∑' j, μ {ω | shape g ω = j}) ≠ ∞ := by
      have hd : Pairwise (Function.onFun Disjoint (fun j => {ω | shape g ω = j})) := by
        intro i j hij
        exact Set.disjoint_left.mpr fun _ hi hj => hij (Eq.trans (Eq.symm hi) hj)
      rw [← measure_iUnion hd (hm g)]
      exact measure_ne_top _ _
    exact ((ENNReal.tendsto_tsum_compl_atTop_zero hfin).eventually
      (gt_mem_nhds (ENNReal.coe_pos.mpr (hδ g)))).exists
  choose good hgood using aux
  refine ⟨good,?_⟩
  rw [ENNReal.tsum_sigma']
  exact lt_of_le_of_lt (ENNReal.tsum_le_tsum fun g => (hgood g).le) hs

end Microstates.ExceptionalPaths
