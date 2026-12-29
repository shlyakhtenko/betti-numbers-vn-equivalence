import Microstates.OrbitLimits

namespace Microstates.OrbitChange
open MatrixTuple MicrostateProfile OrbitWord UniformLift Filter Topology JointTrace
  TracialAction PolynomialModel OrbitDecoder OrbitLimits
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {φ : A →ₚ[ℂ] ℂ} {m n : ℕ} {X : Fin n → A} {Y : Fin m → A}

def Contains (φ : A →ₚ[ℂ] ℂ) (X : Fin n → A) (Y : Fin m → A) : Prop :=
  ∀ i, embed φ (Y i) ∈ closure (embed φ '' (Algebra.adjoin ℂ (Set.range X) : Set A))

variable (h1 : φ 1 = 1) (ht : ∀ a b, φ (a*b) = φ (b*a))
    (hx : ∀ i, IsSelfAdjoint (X i)) (hy : ∀ i, IsSelfAdjoint (Y i))
    (hxy : Contains φ X Y)
include h1 ht hx hy hxy

theorem sequence {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) (x : ∀ k, Space n (M k))
    (hm : ∀ k, x k ∈ microstates φ.toLinearMap X (Jung.cutoff X) (accuracy k) (M k))
    (t : Tolerance) (p : Fin n → Poly m) {ε : ℝ} (he : residual φ X Y p < ε) :
    ∃ k, ∃ y ∈ microstates φ.toLinearMap Y (Jung.cutoff Y) t (M k), error p (x k) y < ε := by
  have hi : Improves φ.toLinearMap X 0 (Jung.cutoff X) M x 0 :=
    improves_of_diagonal fun k => OrbitModel.extend _ _ k
      (le_trans (by norm_num) (Jung.cutoff_ge X)) (hm k)
  have hc (j) : embed φ (Y j) ∈ ClippedModel.core φ X 0 :=
    closure_mono (Set.image_mono (show (Algebra.adjoin ℂ (Set.range X) : Set A) ⊆
      (Algebra.adjoin ℂ (Set.range X ∪ Set.range (0 : ℕ → A)) : Set A) from
        Algebra.adjoin_mono Set.subset_union_left)) (hxy j)
  have h (r : ℕ) (j : Fin m) := ClippedModel.approx h1 ht hx (fun _ => IsSelfAdjoint.zero _)
    hi (hy j) (Jung.cutoff_lt Y j) (hc j) (ε := 1/((r:ℝ)+1)) (by positivity)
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
  obtain ⟨r,hr,hd⟩ := (hw.and ((OrbitLimits.continuity (X := X) ht hu hnorm p).eventually
    (gt_mem_nhds he))).exists
  let y (k : ℕ) : Space m (M k) := fun j => b r j k
  have hl := PolynomialModel.limit X 0 x 0 h1 hM hi
  have hm' := FiniteTolerance.realize (y := y) (X := Y) t hl (hab r) (fun k j => hcut r j k) hr
  have he' := (OrbitLimits.result (y := y) hx hl (hab r) p).eventually (gt_mem_nhds hd)
  obtain ⟨k,hk,hk'⟩ := (hm'.and he').exists
  exact ⟨k,y k,hk,hk'⟩

theorem approx (hyx : Contains φ Y X) :
    Approx φ.toLinearMap X φ.toLinearMap Y := by
  intro ε he
  obtain ⟨p,hp⟩ := OrbitLimits.approximate φ (X := X) (Y := Y) hyx he
  refine ⟨p,fun t => ?_⟩
  by_contra h
  have pick (k : ℕ) : ∃ N ≥ k, ∃ x ∈ microstates φ.toLinearMap X (Jung.cutoff X) (accuracy k) N,
      ¬ ∃ y ∈ microstates φ.toLinearMap Y (Jung.cutoff Y) t N, error p x y < ε := by
    by_contra hh
    apply h
    refine ⟨accuracy k,?_⟩
    filter_upwards [eventually_ge_atTop k] with N hn
    intro x hx'
    exact Classical.byContradiction fun hbad => hh ⟨N,hn,x,hx',hbad⟩
  choose M hM x hm hb using pick
  obtain ⟨k,hk⟩ := sequence h1 ht hx hy hxy (tendsto_atTop_mono hM tendsto_id) x hm t p hp
  exact hb k hk

theorem bounded (hyx : Contains φ Y X) (hb : OrbitRate.Bounded φ.toLinearMap Y) :
    OrbitRate.Bounded φ.toLinearMap X :=
  OrbitDecoder.bounded _ _ _ _ (approx h1 ht hx hy hxy hyx) hb

end
end Microstates.OrbitChange
