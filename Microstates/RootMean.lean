import Microstates.MeanLimit
import Microstates.CutAction
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace Microstates.RootMean
open MeasureTheory Filter Topology InvariantMean Set

variable {Ω G : Type} [MeasurableSpace Ω] [Countable G] [Group G]
    (a : CutAction.Data G Ω) [IsProbabilityMeasure a.μ] (r : ℕ → Ω → G → G)
    (rm : ∀ n x y, MeasurableSet {ω | r n ω x = y})

include rm in
theorem test (n : ℕ) (x : G) (f : G → ℝ) :
    Measurable (fun ω => f (r n ω x)⁻¹) := by
  intro s _
  have e : (fun ω => f (r n ω x)⁻¹) ⁻¹' s =
      ⋃ y, {ω | r n ω x = y} ∩ {ω : Ω | f y⁻¹ ∈ s} := by
    ext ω
    simp
  rw [e]
  exact MeasurableSet.iUnion fun y => (rm n x y).inter (MeasurableSet.const _)

include rm in
theorem mean (rc : ∀ n ω x k, r n (a.act k ω) x * k = r n ω (x*k))
    (ha : ∀ᵐ ω ∂a.μ, ∀ x y, ∀ᶠ n in atTop, r n ω x = r n ω y) :
    Nonempty (Mean G) := by
  let A := fun n (f : G → ℝ) => ∫ ω, f (r n ω 1)⁻¹ ∂a.μ
  have hi (n x) (f : G → ℝ) (hf : Bounded f) :
      Integrable (fun ω => f (r n ω x)⁻¹) a.μ := by
    obtain ⟨C,hC⟩ := hf
    exact Integrable.of_bound (test r rm n x f).aestronglyMeasurable C
      (Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using hC (r n ω x)⁻¹)
  refine MeanLimit.exists_mean A (by intros; simp [A])
    (fun f g hf hg n => integral_add (hi n 1 f hf) (hi n 1 g hg))
    (fun c f _ n => integral_const_mul c _) (fun _ _ hp _ => integral_nonneg fun _ => hp _)
    ?_ ?_
  · intro f C hC n
    simpa [A] using (norm_integral_le_of_norm_le_const (μ := a.μ)
      (f := fun ω => f (r n ω 1)⁻¹) (C := C) (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact hC _))
  intro k f hf
  let g := fun x => f (k*x)
  have he (n) : A n f = ∫ ω, g (r n ω k)⁻¹ ∂a.μ := by
    have eq := integral_map (a.preserves k).measurable.aemeasurable
      ((test r rm n 1 f).aestronglyMeasurable (μ := a.μ.map (a.act k)))
    rw [(a.preserves k).map_eq] at eq
    refine eq.trans (integral_congr_ae (Eventually.of_forall fun ω => ?_))
    have hr := rc n ω 1 k
    rw [one_mul] at hr
    simp [g,← hr]
  obtain ⟨C,hC⟩ := hf
  have hg : Bounded g := ⟨C,fun _ => hC _⟩
  let F := fun n ω => g (r n ω 1)⁻¹ - g (r n ω k)⁻¹
  have lim := tendsto_integral_of_dominated_convergence (μ := a.μ) (F := F)
    (f := fun _ => (0 : ℝ)) (fun _ => C+C)
    (fun n => ((test r rm n 1 g).sub (test r rm n k g)).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans (add_le_add (hC _) (hC _)))
    (ha.mono fun ω hw => tendsto_const_nhds.congr' ((hw 1 k).mono fun n hn => by simp [F,hn]))
  rw [integral_zero] at lim
  exact lim.congr fun n => by
    unfold F
    rw [integral_sub (hi n 1 g hg) (hi n k g hg),he]

end Microstates.RootMean
