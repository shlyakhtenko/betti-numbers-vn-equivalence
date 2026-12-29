import Microstates.Clouds
import Microstates.Packing
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The packing profile and the limit in (4.1)

The tolerance type can be ℕ × {γ : ℝ // 0 < γ}. Each output tolerance is fixed
before choosing the input tolerance. At each tolerance nonempty sets are needed
only for arbitrarily large sizes. We take the logarithm of the maximum of the
count and one, and use positive input counts whenever taking a logarithm of
the multiplicative estimate.
-/

namespace Microstates.AsymptoticPacking

open Filter Topology Real Clouds

noncomputable section

/-- Empty packings contribute zero to the normalized logarithm. -/
def normalized (N m : ℕ) : ℝ := log (max 1 (m : ℝ)) / (N : ℝ) ^ 2

theorem normalized_nonneg (N m : ℕ) : 0 ≤ normalized N m :=
  div_nonneg (log_nonneg (le_max_left _ _)) (sq_nonneg _)

@[simp] theorem normalized_zero (N : ℕ) : normalized N 0 = 0 := by simp [normalized]

variable {d b c ε : ℝ}

/-- The logarithmic loss is log(1/2) divided by N², with no separate
nonemptiness requirement for the output. -/
theorem log_bound {N m n : ℕ} (hN : 0 < N) (hm : 0 < m)
    (hc : 0 < c) (hε : 0 < ε)
    (h : 1 / 2 * (c / ε) ^ (d * (Nat.cast N : ℝ) ^ 2) * m ≤ (n : ℝ)) :
    normalized N m + d * log (c / ε) + log (1 / 2) / (N : ℝ) ^ 2 ≤ normalized N n := by
  have hN' : 0 < (N : ℝ) ^ 2 := by positivity
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hl := log_le_log (by positivity) (h.trans (le_max_right 1 (n : ℝ)))
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_rpow (div_pos hc hε)] at hl
  unfold normalized
  rw [max_eq_right hm']
  field_simp
  linarith only [hl]

/-- In the low-growth case one still needs nonempty inputs arbitrarily far
out. Above zero the normalized logarithm itself guarantees nonemptiness. -/
theorem frequent_positive {m : ℕ → ℕ} (hne : ∃ᶠ N in atTop, 0 < m N)
    {a : ℝ} (ha : a < limsup (fun N => normalized N (m N)) atTop) :
    ∃ᶠ N in atTop, 0 < m N ∧ a < normalized N (m N) := by
  rcases lt_or_ge a 0 with h | h
  · exact hne.mono fun N hn => ⟨hn, h.trans_le (normalized_nonneg _ _)⟩
  have hf := frequently_lt_of_lt_limsup (isCoboundedUnder_le_of_eventually_le _
    (.of_forall fun N => normalized_nonneg N (m N))) ha
  refine hf.mono fun N hn => ⟨Nat.pos_of_ne_zero ?_, hn⟩
  intro hz
  rw [hz, normalized_zero] at hn
  exact h.not_gt hn

/-- Pass to the upper limit in size along nonempty input packings. -/
theorem limsup_bound {m n : ℕ → ℕ} (hc : 0 < c) (hε : 0 < ε)
    (hne : ∃ᶠ N in atTop, 0 < m N)
    (hb : IsBoundedUnder (· ≤ ·) atTop (fun N => normalized N (n N)))
    (h : ∀ᶠ N in atTop,
      1 / 2 * (c / ε) ^ (d * (Nat.cast N : ℝ) ^ 2) * m N ≤ (n N : ℝ)) :
    limsup (fun N => normalized N (m N)) atTop + d * log (c / ε) ≤
      limsup (fun N => normalized N (n N)) atTop := by
  refine (le_limsup_iff (isCoboundedUnder_le_of_eventually_le _
    (.of_forall fun N => normalized_nonneg N (n N))) hb).mpr ?_
  intro y hy
  obtain ⟨a, ha, ha'⟩ := exists_between (sub_lt_iff_lt_add.mpr hy)
  have hcost : Tendsto (fun N : ℕ => log (1 / 2) / (N : ℝ) ^ 2) atTop (𝓝 0) :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).const_div_atTop _
  have hsmall := hcost.eventually (lt_mem_nhds (show y - d * log (c / ε) - a < 0 by linarith))
  refine ((frequent_positive hne ha').and_eventually
    ((eventually_gt_atTop (0 : ℕ)).and (h.and hsmall))).mono ?_
  rintro N ⟨⟨hm, hm'⟩, hN, hcard, hs⟩
  have hle := log_bound hN hm hc hε hcard
  change y - d * log (c / ε) - a < log (1 / 2) / (N : ℝ) ^ 2 at hs
  linarith only [hs, hm', hle]

section Profile

variable {I : Type*} {X : ℕ → Type*} [∀ N, MetricSpace (X N)]
  (E : I → (N : ℕ) → Set (X N))

def rate (r : ℝ) (i : I) (N : ℕ) : ℝ := normalized N (number r (E i N))

def profile (r : ℝ) : ℝ := ⨅ i, limsup (rate E r i) atTop

/-- A finite upper bound at a single scale for each tolerance. -/
def BoundedAt (r : ℝ) : Prop := ∀ i, IsBoundedUnder (· ≤ ·) atTop (rate E r i)

theorem profile_le {r : ℝ} (h : BoundedAt E r) (i : I) :
    profile E r ≤ limsup (rate E r i) atTop := by
  apply ciInf_le _ i
  refine ⟨0, ?_⟩
  rintro _ ⟨j, rfl⟩
  exact le_limsup_of_frequently_le (.of_forall fun _ => normalized_nonneg _ _) (h j)

theorem profile_nonneg [Nonempty I] {r : ℝ} (h : BoundedAt E r) : 0 ≤ profile E r :=
  le_ciInf fun i => le_limsup_of_frequently_le
    (.of_forall fun _ => normalized_nonneg _ _) (h i)

theorem number_pos {Y : Type*} [MetricSpace Y] {U : Set Y} {r : ℝ}
    (ht : TotallyBounded U) (hr : 0 < r) (hu : U.Nonempty) : 0 < number r U := by
  obtain ⟨x, hx⟩ := hu
  have h : Packs r U {x} := by simp [Packs, hx]
  simpa using card_le_number ht hr h

/-- The output tolerance i may determine the stricter input tolerance j. -/
def FiniteBound (b c d ε : ℝ) : Prop :=
  ∀ i, ∃ j, ∀ᶠ N in atTop,
    1 / 2 * (c / ε) ^ (d * (Nat.cast N : ℝ) ^ 2) * number (b * ε) (E j N) ≤
      (number (ε ^ 2) (E i N) : ℝ)

/-- Equation (4.1), after taking the infimum over output tolerances. -/
theorem one_scale [Nonempty I] (ht : ∀ i N, TotallyBounded (E i N))
    (hne : ∀ i, ∃ᶠ N in atTop, (E i N).Nonempty)
    (hb : 0 < b) (hc : 0 < c) (hε : 0 < ε)
    (hcoarse : BoundedAt E (b * ε)) (hfine : BoundedAt E (ε ^ 2))
    (h : FiniteBound E b c d ε) :
    profile E (b * ε) + d * log (c / ε) ≤ profile E (ε ^ 2) := by
  apply le_ciInf
  intro i
  obtain ⟨j, hj⟩ := h i
  refine (add_le_add_left (profile_le E hcoarse j) _).trans ?_
  exact limsup_bound (m := fun N => number (b * ε) (E j N))
    (n := fun N => number (ε ^ 2) (E i N)) hc hε
    ((hne j).mono fun N => number_pos (ht j N) (mul_pos hb hε)) (hfine i) hj

theorem dimension_bound [Nonempty I] (ht : ∀ i N, TotallyBounded (E i N))
    (hne : ∀ i, ∃ᶠ N in atTop, (E i N).Nonempty)
    (hb : 0 < b) (hc : 0 < c)
    (hbd : ∀ r > 0, BoundedAt E r)
    (hslope : IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) (Packing.slope (profile E)))
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), FiniteBound E b c d ε) :
    d ≤ limsup (Packing.slope (profile E)) (𝓝[>] (0 : ℝ)) := by
  apply Packing.slope_lower_bound hb hc hslope
  · filter_upwards [eventually_mem_nhdsWithin] with r hr
    exact profile_nonneg E (hbd r hr)
  filter_upwards [eventually_mem_nhdsWithin, h] with ε hε hstep
  exact one_scale E ht hne hb hc hε (hbd _ (mul_pos hb hε)) (hbd _ (pow_pos hε 2)) hstep

end Profile

section Volume

open Metric MeasureTheory

/-- Euclidean volume controls the number of disjoint balls for any real norm
on the finite-dimensional ambient space. -/
theorem packing_upper {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {U : Set V} {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R)
    (hU : U ⊆ closedBall 0 R) :
    (number r U : ℝ) ≤ ((r + R) / r) ^ Module.finrank ℝ V := by
  letI : MeasurableSpace V := borel V
  letI : BorelSpace V := ⟨rfl⟩
  letI : ProperSpace V := FiniteDimensional.proper_real V
  let μ : Measure V := Measure.addHaar
  obtain ⟨S, hS, hn⟩ := exists_largest ((isCompact_closedBall (0 : V) R).totallyBounded.subset hU) hr
  have hs : (⋃ x ∈ S, ball x r) ⊆ ball (0 : V) (r + R) := by
    intro y hy
    obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.mp hy
    exact mem_ball.mpr ((dist_triangle y x 0).trans_lt
      (add_lt_add_of_lt_of_le (mem_ball.mp hyx) (mem_closedBall.mp (hU (hS.1 hx)))))
  have hm := measureReal_mono (μ := μ) hs measure_ball_lt_top.ne
  rw [measureReal_biUnion_finset hS.2 (fun _ _ => measurableSet_ball)
    (fun _ _ => measure_ball_lt_top.ne)] at hm
  have ht : (∑ x ∈ S, μ.real (ball x r)) = (number r U : ℝ) * μ.real (ball 0 r) := by
    simp_rw [μ.addHaar_real_ball_center _ r]
    rw [Finset.sum_const, hn, nsmul_eq_mul]
  have hu := μ.addHaar_ball_mul_of_pos (0 : V) (show 0 < (r + R) / r by positivity) r
  rw [div_mul_cancel₀ _ hr.ne'] at hu
  rw [ht, measureReal_def μ (ball 0 (r + R)), hu, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)] at hm
  exact le_of_mul_le_mul_right hm
    (ENNReal.toReal_pos (measure_ball_pos μ 0 hr).ne' measure_ball_lt_top.ne)

variable {I : Type*} {V : ℕ → Type*}
    [∀ N, NormedAddCommGroup (V N)] [∀ N, NormedSpace ℝ (V N)] [∀ N, FiniteDimensional ℝ (V N)]
    (E : I → (N : ℕ) → Set (V N)) {R n : ℝ}
    (hR : 0 ≤ R) (hcut : ∀ i N, E i N ⊆ closedBall 0 R)
    (hdim : ∀ N, (Module.finrank ℝ (V N) : ℝ) ≤ n * (N : ℝ) ^ 2)

include hcut in
theorem totallyBounded (i : I) (N : ℕ) : TotallyBounded (E i N) := by
  letI : ProperSpace (V N) := FiniteDimensional.proper_real _
  exact (isCompact_closedBall _ _).totallyBounded.subset (hcut i N)

include hR hcut hdim

theorem rate_upper {r : ℝ} (hr : 0 < r) (i : I) :
    ∀ᶠ N in atTop, rate E r i N ≤ n * log ((r + R) / r) := by
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have ha : 1 ≤ (r + R) / r := (one_le_div hr).mpr (le_add_of_nonneg_right hR)
  have hm : max 1 (number r (E i N) : ℝ) ≤ ((r + R) / r) ^ Module.finrank ℝ (V N) :=
    max_le (one_le_pow₀ ha) (packing_upper hr hR (hcut i N))
  have hlog := log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hm
  rw [log_pow] at hlog
  unfold rate normalized
  apply (div_le_iff₀ (by positivity : 0 < (N : ℝ) ^ 2)).mpr
  exact hlog.trans ((mul_le_mul_of_nonneg_right (hdim N) (log_nonneg ha)).trans_eq
    (mul_right_comm _ _ _))

theorem boundedAt {r : ℝ} (hr : 0 < r) : BoundedAt E r :=
  fun i => isBoundedUnder_of_eventually_le (rate_upper E hR hcut hdim hr i)

theorem profile_upper [Nonempty I] {r : ℝ} (hr : 0 < r) :
    profile E r ≤ n * log ((r + R) / r) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  refine (profile_le E (boundedAt E hR hcut hdim hr) i).trans ?_
  exact limsup_le_of_le (isCoboundedUnder_le_of_eventually_le _
    (.of_forall fun N => normalized_nonneg _ _)) (rate_upper E hR hcut hdim hr i)

theorem slope_bounded [Nonempty I] (hn : 0 ≤ n) :
    IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) (Packing.slope (profile E)) := by
  apply isBoundedUnder_of_eventually_le (a := n * (log (1 + R) + 1))
  have hs : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < 1 :=
    (gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  filter_upwards [eventually_mem_nhdsWithin, hs,
    tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot (-1))] with r hr hu hl
  change 0 < r at hr
  have hl' : 1 ≤ -log r := by linarith
  unfold Packing.slope
  rw [abs_of_neg (by linarith : log r < 0)]
  refine (div_le_iff₀ (zero_lt_one.trans_le hl')).mpr
    ((profile_upper E hR hcut hdim hr).trans ?_)
  rw [mul_assoc, log_div (by positivity) hr.ne']
  apply mul_le_mul_of_nonneg_left _ hn
  have h1 := log_le_log (show 0 < r + R by positivity) (add_le_add_left hu.le R)
  have h2 := mul_le_mul_of_nonneg_left hl' (log_nonneg (le_add_of_nonneg_right hR))
  linarith

/-- The only geometric inputs here are a common cutoff ball, an O(N²)
dimension bound and nonempty microstate sets at arbitrarily large sizes. -/
theorem dimension_finite [Nonempty I] (hn : 0 ≤ n)
    (hne : ∀ i, ∃ᶠ N in atTop, (E i N).Nonempty)
    (hb : 0 < b) (hc : 0 < c)
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), FiniteBound E b c d ε) :
    d ≤ limsup (Packing.slope (profile E)) (𝓝[>] (0 : ℝ)) :=
  dimension_bound E (totallyBounded E hcut) hne hb hc
    (fun _ => boundedAt E hR hcut hdim) (slope_bounded E hR hcut hdim hn) h

end Volume

section Clouds

open Metric MeasureTheory

variable {I : Type*} {V Ω : ℕ → Type*}
    [∀ N, NormedAddCommGroup (V N)] [∀ N, NormedSpace ℝ (V N)]
    [∀ N, MeasurableSpace (Ω N)]
    (E : I → (N : ℕ) → Set (V N)) (μ : ∀ N, Measure (Ω N))

/-- Success and small-ball estimates for the proposed perturbations. The
choice of input tolerance is independent of N once the output is specified. -/
def CloudEstimates (L C c d ε : ℝ) : Prop :=
  ∀ i, ∃ j, ∀ᶠ N in atTop, ∃ Q : V N → Ω N → V N,
    (∀ x ∈ E j N, 1 / 2 ≤ (μ N).real {ω | ∃ y ∈ E i N,
      ‖y - x - ε • Q x ω‖ ≤ (C + 2) * ε ^ 2 ∧ ‖y - x‖ ≤ L * ε}) ∧
    (∀ x ∈ E j N, ∀ z : V N, (μ N).real {ω | ‖Q x ω - z‖ ≤ (C + 4) * ε} ≤
      (ε / c) ^ (d * (N : ℝ) ^ 2))

variable [∀ N, IsFiniteMeasure (μ N)] {L C : ℝ}

theorem finite_bound_of_clouds (ht : ∀ i N, TotallyBounded (E i N))
    (hL : 0 ≤ L) (hc : 0 < c) (hε : 0 < ε) (hsmall : ε ≤ 1)
    (h : CloudEstimates E μ L C c d ε) : FiniteBound E (2 * L + 2) c d ε := by
  intro i
  obtain ⟨j, hj⟩ := h i
  refine ⟨j, ?_⟩
  filter_upwards [hj] with N hN
  obtain ⟨Q, hsucc, hball⟩ := hN
  exact Clouds.normed_finite_size (μ := μ N) (Q := Q) (C := C)
    (ht i N) (ht j N) hε hsmall hc hL hsucc hball

/-- The asymptotic packing conclusion from the two finite-size probability
estimates, including the infimum over tolerances and both upper limits. -/
theorem dimension_of_clouds [Nonempty I] [∀ N, FiniteDimensional ℝ (V N)] {R n : ℝ}
    (hR : 0 ≤ R) (hn : 0 ≤ n) (hcut : ∀ i N, E i N ⊆ closedBall 0 R)
    (hdim : ∀ N, (Module.finrank ℝ (V N) : ℝ) ≤ n * (N : ℝ) ^ 2)
    (hne : ∀ i, ∃ᶠ N in atTop, (E i N).Nonempty)
    (hL : 0 ≤ L) (hc : 0 < c)
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), CloudEstimates E μ L C c d ε) :
    d ≤ limsup (Packing.slope (profile E)) (𝓝[>] (0 : ℝ)) := by
  apply dimension_finite E hR hcut hdim hn hne
    (show 0 < 2 * L + 2 by positivity) hc
  have hs : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 :=
    (gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  filter_upwards [eventually_mem_nhdsWithin, hs, h] with ε hε hsmall hcloud
  exact finite_bound_of_clouds E μ (totallyBounded E hcut) hL hc hε hsmall.le hcloud

end Clouds

end

end Microstates.AsymptoticPacking
