import Microstates.SplitCounts

namespace Microstates.ChaosConvolution
open FirstSplit SplitCounts MeasureTheory Set Complementation
open scoped ENNReal
noncomputable section
variable {G K : Type*} [Group G] [Countable G] [Fintype K]
    (c : K → G → GroupHilbert G) (g : G) (t : ℝ)

theorem add (n : ℕ) (p : ℕ → G → ℝ → ℝ≥0∞)
    (hp : ∀ i h, AEMeasurable (p i h) (volume.restrict (Ioc 0 t))) :
    (∑ i : Fin (n+1), step c g (fun h s => p i.val h s * p (n-i.val) (h⁻¹*g) s) t) =
      step c g (fun h s => conv (fun i => p i h s) (fun i => p i (h⁻¹*g) s) n) t := by
  let f (i : Fin (n+1)) (h : G) (s : ℝ) := p i.val h s * p (n-i.val) (h⁻¹*g) s
  have hm (i : Fin (n+1)) : AEMeasurable (fun s => atom c g (t - s) *
      ∑' h, ENNReal.ofReal (CocycleRates.row c g h) * f i h s) (volume.restrict (Ioc 0 t)) :=
    ((measurable_atom c g).comp (measurable_const.sub measurable_id)).aemeasurable.mul
      (AEMeasurable.tsum fun h => aemeasurable_const.mul ((hp i.val h).mul (hp _ _)))
  unfold step
  rw [← lintegral_finsetSum' _ (fun i _ => hm i)]
  simp only [← Finset.mul_sum, ← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable),
    conv, Finset.sum_range, f]

end
end Microstates.ChaosConvolution
