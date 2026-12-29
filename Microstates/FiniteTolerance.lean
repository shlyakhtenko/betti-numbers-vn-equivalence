import Microstates.WordContinuity

namespace Microstates.FiniteTolerance
open scoped ComplexOrder Matrix.Norms.L2Operator
open MatrixTuple MicrostateProfile UniformLift Filter Topology TracialAction
  JointTrace ClippedModel
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {n : ℕ} {M : ℕ → ℕ} {X Y : Fin n → A} {S : ℕ → A} {x : ∀ k, Space n (M k)}
    {s : ∀ k, ℕ → selfAdjoint (Mat (M k))} {R : ℝ} {φ : A →ₚ[ℂ] ℂ}

omit [StarOrderedRing A] in
theorem realize (i : Tolerance) {D : Subalgebra ℂ (A × (∀ k, Mat (M k)))}
    {y : ∀ k, Space n (M k)} (ht : traceLimit D φ.toLinearMap atTop)
    (hy : ∀ j, paired D (Y j) (fun k => matrix (y k) j))
    (hcut : ∀ k j, ‖matrix (y k) j‖ ≤ R)
    (hw : ∀ p : List (Fin n), p.length ≤ i.m → ‖φ (word Y p) - φ (word X p)‖ < i.γ) :
    ∀ᶠ k in atTop, y k ∈ microstates φ.toLinearMap X R i (M k) := by
  have h : ∀ᶠ k in atTop, ∀ p ∈ {p : List (Fin n) | p.length ≤ i.m},
      ‖tr (word (matrix (y k)) p) - φ (word X p)‖ < i.γ := by
    refine (eventually_all_finite (List.finite_length_le (Fin n) i.m)).2 fun p hp => ?_
    have hn := ht _ _ (word_mem D (x := fun k => matrix (y k)) hy p)
    exact (hn.sub_const (φ (word X p))).norm.eventually (gt_mem_nhds (hw p hp))
  filter_upwards [h] with k hk
  exact ⟨hcut k, fun p _ hd => hk p hd⟩

theorem approximate (hφ : φ 1 = 1) (htr : ∀ a b, φ (a*b) = φ (b*a))
    (hx : ∀ j, IsSelfAdjoint (X j)) (hs : ∀ j, IsSelfAdjoint (S j))
    (hM : Tendsto M atTop atTop) (hi : Improves φ.toLinearMap X S R M x s)
    (hy : ∀ j, IsSelfAdjoint (Y j)) (hn : ∀ j, ‖Y j‖ < R)
    (hc : ∀ j, embed φ (Y j) ∈ core φ X S)
    (hlaw : ∀ w, φ (word Y w) = φ (word X w)) (i : Tolerance) {η : ℝ} (he : 0 < η) :
    ∃ (U : Fin n → A) (y : ∀ k, Space n (M k)),
      (∀ j, paired (PolynomialModel.model X S x s) (U j) (fun k => matrix (y k) j)) ∧
      (∀ j, IsSelfAdjoint (U j)) ∧ (∀ j, dist (embed φ (U j)) (embed φ (Y j)) < η) ∧
      ∀ᶠ k in atTop, y k ∈ microstates φ.toLinearMap X R i (M k) := by
  have h (r : ℕ) (j : Fin n) := ClippedModel.approx hφ htr hx hs hi (hy j) (hn j) (hc j)
    (ε := 1/((r:ℝ)+1)) (by positivity)
  choose a b hab hsa hnorm hcut hdist using h
  have ht (j : Fin n) : Tendsto (fun r => embed φ (a r j)) atTop (𝓝 (embed φ (Y j))) := by
    refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)]
      with r hr using (hdist r j).trans hr
  have hw : ∀ᶠ r in atTop, ∀ p ∈ {p : List (Fin n) | p.length ≤ i.m},
      ‖φ (word (a r) p) - φ (word X p)‖ < i.γ := by
    refine (eventually_all_finite (List.finite_length_le (Fin n) i.m)).2 fun p _ => ?_
    have hm := WordContinuity.moments htr ht hnorm p
    rw [hlaw p] at hm
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp hm i.γ i.pos
  obtain ⟨r,hr,hd⟩ := (hw.and (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds he))).exists
  let y (k : ℕ) : Space n (M k) := fun j => b r j k
  refine ⟨a r,y,hab r,hsa r,fun j => (hdist r j).trans hd,?_⟩
  exact realize i (PolynomialModel.limit X S x s hφ hM hi) (hab r) (fun k j => hcut r j k) hr

end
end Microstates.FiniteTolerance
