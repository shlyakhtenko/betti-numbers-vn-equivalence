import Microstates.OrbitInvariant

namespace Microstates.GeneratedModels
open OrbitChange
open MatrixTuple MicrostateProfile OrbitWord UniformLift Filter Topology JointTrace
  TracialAction PolynomialModel OrbitDecoder OrbitLimits
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {φ : A →ₚ[ℂ] ℂ} {m n : ℕ} {X : Fin n → A} {Y : Fin m → A}

variable (h1 : φ 1 = 1) (ht : ∀ a b, φ (a*b) = φ (b*a))
    (hx : ∀ i, IsSelfAdjoint (X i)) (hy : ∀ i, IsSelfAdjoint (Y i))
    (hxy : Contains φ X Y)
include h1 ht hx hy hxy

theorem sequence {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) (x : ∀ k, Space n (M k))
    (hm : ∀ k, x k ∈ microstates φ.toLinearMap X (Jung.cutoff X) (accuracy k) (M k))
    (t : Tolerance) {R : ℝ} (hR : ∀ j, ‖Y j‖ < R) (l : ℕ) :
    ∃ N ≥ l, (microstates φ.toLinearMap Y R t N).Nonempty := by
  have hi : Improves φ.toLinearMap X 0 (Jung.cutoff X) M x 0 :=
    improves_of_diagonal fun k => OrbitModel.extend _ _ k
      (le_trans (by norm_num) (Jung.cutoff_ge X)) (hm k)
  have hc (j) : embed φ (Y j) ∈ ClippedModel.core φ X 0 :=
    closure_mono (Set.image_mono (show (Algebra.adjoin ℂ (Set.range X) : Set A) ⊆
      (Algebra.adjoin ℂ (Set.range X ∪ Set.range (0 : ℕ → A)) : Set A) from
        Algebra.adjoin_mono Set.subset_union_left)) (hxy j)
  have h (r : ℕ) (j : Fin m) := ClippedModel.approx h1 ht hx (fun _ => IsSelfAdjoint.zero _)
    hi (hy j) (hR j) (hc j) (ε := 1/((r:ℝ)+1)) (by positivity)
  choose a b hab hsa hnorm hcut hdist using h
  have hu (j : Fin m) : Tendsto (fun r => embed φ (a r j)) atTop (𝓝 (embed φ (Y j))) := by
    refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)]
      with r hr using (hdist r j).trans hr
  have hw : ∀ᶠ r in atTop, ∀ w ∈ {w : List (Fin m) | w.length ≤ t.m},
      ‖φ (word (a r) w) - φ (word Y w)‖ < t.γ := by
    refine (eventually_all_finite (List.finite_length_le (Fin m) t.m)).2 fun w _ => ?_
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp
      (WordContinuity.moments ht hu hnorm w) t.γ t.pos
  obtain ⟨r,hr⟩ := hw.exists
  let y (k : ℕ) : Space m (M k) := fun j => b r j k
  have hl := PolynomialModel.limit X 0 x 0 h1 hM hi
  have hm' := FiniteTolerance.realize (y := y) (X := Y) t hl (hab r) (fun k j => hcut r j k) hr
  obtain ⟨k,hk,hkl⟩ := (hm'.and (hM.eventually (eventually_ge_atTop l))).exists
  exact ⟨M k,hkl,y k,hk⟩

theorem approx (h : Approximable φ.toLinearMap X (Jung.cutoff X))
    {R : ℝ} (hR : ∀ j, ‖Y j‖ < R) : Approximable φ.toLinearMap Y R := by
  have pick (k : ℕ) := frequently_atTop.mp (h (accuracy k)) k
  choose M hM x hx' using pick
  intro t
  exact frequently_atTop.mpr (sequence h1 ht hx hy hxy (tendsto_atTop_mono hM tendsto_id) x hx' t hR)

end
end Microstates.GeneratedModels
