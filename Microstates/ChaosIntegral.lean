import Microstates.ChaosStep
import Microstates.ProjectedLimit

namespace Microstates.ChaosIntegral
open TraceDistance TraceProjection InverseRotation StepIsometry
noncomputable section
variable {A I : Type*} [CStarAlgebra A] {τ : A →ₗ[ℂ] ℂ}
  {W : ℝ → StarSubalgebra ℂ A} {S : ℝ → I → A}
  {a b c d : ℝ} {x y r s : A} {i j : I}

open ChaosWord ChaosInterval ChaosParseval ChaosPosition ChaosTruncate Filter
open scoped Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : A →ₗ[ℂ] H) (hJ : ∀ x y, inner ℂ (J x) (J y) = τ (star x * y))
    [DecidableEq I] (ht : FaithfulTrace τ) (hs : Increments τ W S)
    {t : ℝ} {n m : ℕ}

open ProjectedLimit Set MeasureTheory

include hJ ht hs

theorem remove (x : A) (z : ℂ) (n m : ℕ) (t : ℝ) :
    proj J (position S t n m) (J (x - z • (1 : A))) =
      proj J (position S t n m) (J x) := by
  have hz : proj J (position S t n m) (J 1) = 0 := by
    refine characterize J _ _ _ (zero_mem _) ?_
    intro y hy
    rw [sub_zero,hJ]
    exact layers ht hs (show (1 : A) ∈ layer S t 0 from Submodule.subset_span (.scalar t))
      (ChaosPosition.into hy) (by omega)
  rw [map_sub,map_smul,map_sub,map_smul,hz,smul_zero,sub_zero]

theorem limit {U V : ℝ → I → A} {u : ℕ → ℕ → ℝ} {q : ℕ → ℕ}
    {F : ℕ → Finset I} {w : ℝ → I → ℂ} {z : ℂ}
    {f : I → ℝ → ℝ} {bound : I → ℝ}
    (ht0 : 0 ≤ t) (p : ∀ k, Partition (u k) (q k) t) (hm : MeshZero u q)
    (hF : Tendsto F atTop atTop) (hU : StepIsometry.Adapted W U) (hV : StepIsometry.Adapted W V)
    (hc : ∀ i, ContinuousOn (f i) (Icc 0 t)) (hb : Summable bound)
    (hf : ∀ i, ∀ s ∈ Icc 0 t, ‖f i s‖ ≤ bound i)
    (he : ∀ i, ∀ s ∈ Icc 0 t, ‖w s i‖^2 *
      (energy J (layer S s n) (J (U s i)) * energy J (layer S s m) (J (V s i))) = f i s)
    (hl : Tendsto (fun k => square τ (StepIsometry.integral (F k) S w U V (u k) (q k) -
       (x - z • (1 : A)))) atTop (𝓝 0)) :
    energy J (position S t n m) (J x) = ∫ s in (0 : ℝ)..t, ∑' i, f i s := by
  let R := fun k => StepIsometry.integral (F k) S w U V (u k) (q k)
  have hv : Tendsto (fun k => J (R k)) atTop (𝓝 (J (x - z • (1 : A)))) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp_rw [ChaosStep.square_eq J hJ, map_sub] at hl
    simpa only [R,Real.sqrt_zero,Real.sqrt_sq (norm_nonneg _),dist_eq_norm,map_sub] using hl.sqrt
  have h := (((proj J (position S t n m)).continuous.tendsto _).comp hv).norm.pow 2
  rw [remove J hJ ht hs] at h
  refine tendsto_nhds_unique h ((riemann_series ht0 p hm hF hc hb hf).congr' ?_)
  filter_upwards with k
  symm
  change energy J (position S t n m) (J (R k)) = _
  unfold R
  rw [ChaosStep.isometry J hJ ht hs _ _ _ _ hU hV (p k)]
  refine Finset.sum_congr rfl fun l hl => congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => ?_)
  exact he i _ ⟨(p k).nonneg l, (p k).le_end (Finset.mem_range.mp hl).le⟩

end
end Microstates.ChaosIntegral
