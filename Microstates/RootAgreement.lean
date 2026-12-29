import Mathlib.MeasureTheory.Measure.MeasureSpace
import Microstates.TreeRoute
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecificLimits.Normed

namespace Microstates.RootAgreement
open MeasureTheory Filter
open scoped ENNReal

variable {Ω G : Type} [MeasurableSpace Ω] [Countable G]

theorem agree (μ : Measure Ω) (T : Ω → SimpleGraph G) (ht : ∀ ω, (T ω).Connected)
    (r : ℕ → Ω → G → G)
    (hb : ∀ n x y, μ {ω | (T ω).Adj x y ∧ r n ω x ≠ r n ω y} ≤
      ENNReal.ofReal ((1/2 : ℝ)^n) + ENNReal.ofReal ((1/2 : ℝ)^n)) :
    ∀ᵐ ω ∂μ, ∀ x y, ∀ᶠ n in atTop, r n ω x = r n ω y := by
  have hs : (∑' n : ℕ, ENNReal.ofReal ((1/2 : ℝ)^n)) ≠ ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    exact ENNReal.ofReal_ne_top
  have ha (x y) : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      ω ∉ {ω | (T ω).Adj x y ∧ r n ω x ≠ r n ω y} := by
    apply ae_eventually_notMem
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum (fun n => hb n x y))
    rw [ENNReal.tsum_add]
    exact ENNReal.add_ne_top.mpr ⟨hs,hs⟩
  filter_upwards [ae_all_iff.mpr fun x => ae_all_iff.mpr (ha x)] with ω hw
  intro x y
  obtain ⟨w⟩ := (ht ω).preconnected x y
  induction w with
  | nil => exact Eventually.of_forall fun _ => rfl
  | @cons u v z adj w ih =>
    filter_upwards [hw u v,ih] with n hn hi
    exact (show r n ω u = r n ω v by
      by_contra ne
      exact hn ⟨adj,ne⟩).trans hi

end Microstates.RootAgreement
