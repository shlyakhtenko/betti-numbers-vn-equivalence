import Microstates.PackingScale
import Microstates.OrbitChange

namespace Microstates.AlgebraChange
open MatrixTuple MicrostateProfile OrbitWord UniformLift Filter Topology JointTrace
  TracialAction PolynomialModel OrbitDecoder OrbitLimits OrbitChange Metric
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {φ : A →ₚ[ℂ] ℂ} {m n : ℕ} {X : Fin n → A} {Y : Fin m → A}

theorem contains (φ : A →ₚ[ℂ] ℂ)
    (e : Algebra.adjoin ℂ (Set.range X) = Algebra.adjoin ℂ (Set.range Y)) :
    Contains φ X Y := by
  intro i
  apply subset_closure
  rw [e]
  exact Set.mem_image_of_mem _ (Algebra.subset_adjoin (Set.mem_range_self i))

variable (h1 : φ 1 = 1) (ht : ∀ a b, φ (a*b) = φ (b*a))
    (hx : ∀ i, IsSelfAdjoint (X i)) (hy : ∀ i, IsSelfAdjoint (Y i))
    (e : Algebra.adjoin ℂ (Set.range X) = Algebra.adjoin ℂ (Set.range Y))
include h1 ht hx hy e

theorem models (h : Approximable φ.toLinearMap X (Jung.cutoff X)) :
    Approximable φ.toLinearMap Y (Jung.cutoff Y) := by
  obtain ⟨_,hp⟩ := OrbitChange.approx h1 ht hx hy (contains φ e) (contains φ e.symm)
    1 one_pos
  intro t
  obtain ⟨s,hs⟩ := hp t
  refine ((h s).and_eventually hs).mono ?_
  rintro N ⟨⟨x,hm⟩,hn⟩
  obtain ⟨y,hy',_⟩ := hn x hm
  exact ⟨y,hy'⟩

/-- A fixed polynomial recovers X from Y at every resolution. -/
theorem fixed :
    ∃ p : Fin n → Poly m, ∀ ε > (0:ℝ), ∀ t : Tolerance, ∃ s : Tolerance,
      ∀ᶠ N : ℕ in atTop, ∀ x ∈ microstates φ.toLinearMap X (Jung.cutoff X) s N,
        ∃ y ∈ microstates φ.toLinearMap Y (Jung.cutoff Y) t N, error p x y < ε := by
  have gen (i) : X i ∈ Algebra.adjoin ℂ (Set.range Y) := by
    rw [← e]
    exact Algebra.subset_adjoin (Set.mem_range_self i)
  choose p hp using fun i => OrbitModel.polynomial Y (gen i)
  refine ⟨p,fun ε he t => ?_⟩
  have hr : OrbitLimits.residual φ X Y p < ε := by simpa [OrbitLimits.residual,hp] using he
  by_contra h
  have pick (k : ℕ) : ∃ N ≥ k,
      ∃ x ∈ microstates φ.toLinearMap X (Jung.cutoff X) (accuracy k) N,
      ¬ ∃ y ∈ microstates φ.toLinearMap Y (Jung.cutoff Y) t N, error p x y < ε := by
    by_contra hh
    apply h
    refine ⟨accuracy k,?_⟩
    filter_upwards [eventually_ge_atTop k] with N hn
    intro x hx'
    exact Classical.byContradiction fun hbad => hh ⟨N,hn,x,hx',hbad⟩
  choose M hM x hm hb using pick
  obtain ⟨k,hk⟩ := OrbitChange.sequence h1 ht hx hy (contains φ e)
    (tendsto_atTop_mono hM tendsto_id) x hm t p hr
  exact hb k hk

theorem compare :
    ∃ C > (0:ℝ), ∀ r > 0,
      profile φ.toLinearMap X (Jung.cutoff X) (C*r) ≤
      profile φ.toLinearMap Y (Jung.cutoff Y) r := by
  have hX : 0 ≤ Jung.cutoff X := le_trans (by norm_num) (Jung.cutoff_ge X)
  have hY : 0 ≤ Jung.cutoff Y := le_trans (by norm_num) (Jung.cutoff_ge Y)
  obtain ⟨p,hp⟩ := fixed h1 ht hx hy e
  obtain ⟨L,hL,hl⟩ := estimate p hY
  refine ⟨2+2*L,by positivity,fun r hr => ?_⟩
  have hr' : 0 < (2+2*L)*r := by positivity
  apply le_ciInf
  intro t
  obtain ⟨s,hs⟩ := hp r hr t
  refine (AsymptoticPacking.profile_le _ (bounded φ.toLinearMap X hX hr') s).trans ?_
  refine limsup_le_limsup ?_ (isCoboundedUnder_le_of_eventually_le _
    (.of_forall fun N => AsymptoticPacking.normalized_nonneg _ _))
    (bounded φ.toLinearMap Y hY hr t)
  filter_upwards [hs] with N hN
  choose! f hf he using hN
  have hc := PackingScale.transfer
    ((isCompact_closedBall _ _).totallyBounded.subset (cutoff_ball φ.toLinearMap X hX s N))
    ((isCompact_closedBall _ _).totallyBounded.subset (cutoff_ball φ.toLinearMap Y hY t N))
    hr' hr f (fun {x} h => hf x h) (by
      intro x a y b hd
      have hu := hl x y (f x) (f y) (hf x a).1 (hf y b).1
      linarith only [hu,he x a,he y b,mul_lt_mul_of_pos_left hd hL])
  exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity)
    (max_le_max le_rfl (Nat.cast_le.mpr hc))) (sq_nonneg _)

theorem le (a : Approximable φ.toLinearMap X (Jung.cutoff X))
    (b : Approximable φ.toLinearMap Y (Jung.cutoff Y)) :
    Jung.deltaZero φ.toLinearMap X a ≤ Jung.deltaZero φ.toLinearMap Y b := by
  rw [Jung.deltaZero_eq,Jung.deltaZero_eq]
  obtain ⟨C,hc,h⟩ := compare h1 ht hx hy e
  have hX : 0 ≤ Jung.cutoff X := le_trans (by norm_num) (Jung.cutoff_ge X)
  have hY : 0 ≤ Jung.cutoff Y := le_trans (by norm_num) (Jung.cutoff_ge Y)
  exact PackingScale.slope_le hc h (slope_nonneg φ.toLinearMap X hX)
    (AsymptoticPacking.slope_bounded _ (by positivity) (cutoff_ball φ.toLinearMap Y hY)
      (finrank_le m) (Nat.cast_nonneg _))

theorem invariant (a : Approximable φ.toLinearMap X (Jung.cutoff X))
    (b : Approximable φ.toLinearMap Y (Jung.cutoff Y)) :
    Jung.deltaZero φ.toLinearMap X a = Jung.deltaZero φ.toLinearMap Y b :=
  le_antisymm (le h1 ht hx hy e a b) (le h1 ht hy hx e.symm b a)

end
end Microstates.AlgebraChange
