import Microstates.StepIsometry
import Microstates.Aggregate
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Passing from projected step sums to the integral equation in Lemma 3.4

The noise truncations and subdivisions can vary simultaneously. Summability
of the squared coefficients gives uniform convergence of the scalar series,
and uniform continuity of its sum controls the quadrature error. The operator
input is convergence in trace square of the approximating stochastic sums.
-/

namespace Microstates.ProjectedLimit

open Filter MeasureTheory Set InverseRotation TraceProjection TraceDistance
open scoped Topology

set_option maxHeartbeats 800000

noncomputable section

variable {t : ℝ} {u : ℕ → ℕ → ℝ} {n : ℕ → ℕ}

/-- All subinterval lengths eventually become arbitrarily small. -/
def MeshZero (u : ℕ → ℕ → ℝ) (n : ℕ → ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ m in atTop, ∀ k < n m, u m (k+1) - u m k < δ

private theorem quadrature {v : ℕ → ℝ} {N : ℕ} (p : Partition v N t)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 t)) {η : ℝ}
    (he : ∀ k < N, ∀ x ∈ Ioc (v k) (v (k+1)), dist (f x) (g (v k)) ≤ η) :
    dist (∫ s in (0 : ℝ)..t, f s)
      (∑ k ∈ Finset.range N, (v (k+1) - v k) * g (v k)) ≤ η * t := by
  have hi (k : ℕ) (hk : k < N) : IntervalIntegrable f volume (v k) (v (k+1)) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (p.mono (Nat.le_succ k))]
    exact hf.mono (Icc_subset_Icc (p.nonneg _) (p.le_end hk))
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hi
  rw [p.zero, p.last] at hsum
  rw [Real.dist_eq, ← hsum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ k ∈ Finset.range N, η * (v (k+1) - v k) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk' := Finset.mem_range.mp hk
      have hle := p.mono (Nat.le_succ k)
      have h : ∀ x ∈ uIoc (v k) (v (k+1)), ‖f x - g (v k)‖ ≤ η := by
        rw [uIoc_of_le hle]
        exact fun x hx ↦ by rw [← dist_eq_norm]; exact he k hk' x hx
      have h' := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun x ↦ f x - g (v k)) h
      rw [intervalIntegral.integral_sub (hi k hk') intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hle)] at h'
      exact h'
    _ = η * t := by rw [← Finset.mul_sum, Finset.sum_range_sub, p.zero, p.last, sub_zero]

/-- Riemann summation with a simultaneous, uniformly convergent approximation
of the integrand. Only the limiting integrand must be continuous. -/
theorem riemann {f : ℝ → ℝ} {g : ℕ → ℝ → ℝ} (ht : 0 ≤ t)
    (p : ∀ m, Partition (u m) (n m) t) (hm : MeshZero u n)
    (hf : ContinuousOn f (Icc 0 t)) (hg : TendstoUniformlyOn g f atTop (Icc 0 t)) :
    Tendsto (fun m ↦ ∑ k ∈ Finset.range (n m), (u m (k+1) - u m k) * g m (u m k))
      atTop (𝓝 (∫ s in (0 : ℝ)..t, f s)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  let η := ε / (t + 1)
  have hη : 0 < η := div_pos hε (by positivity)
  have hη' : η * t < ε := by
    have h := mul_lt_mul_of_pos_left (lt_add_one t) hη
    rwa [show η * (t + 1) = ε from div_mul_cancel₀ _ (by positivity : t + 1 ≠ 0)] at h
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) (η / 2) (half_pos hη)
  filter_upwards [hm δ hδ, Metric.tendstoUniformlyOn_iff.mp hg (η / 2) (half_pos hη)]
    with m hmesh happrox
  rw [dist_comm]
  refine lt_of_le_of_lt (quadrature (p m) hf ?_) hη'
  intro k hk x hx
  have hu : u m k ∈ Icc (0 : ℝ) t := ⟨(p m).nonneg k, (p m).le_end hk.le⟩
  have hxt : x ∈ Icc (0 : ℝ) t := ⟨hu.1.trans hx.1.le, hx.2.trans ((p m).le_end hk)⟩
  have hdist : dist x (u m k) < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1.le)]
    exact (sub_le_sub_right hx.2 _).trans_lt (hmesh k hk)
  refine (dist_triangle _ (f (u m k)) _).trans ?_
  exact (add_lt_add (hd x hxt _ hu hdist) (happrox _ hu)).le.trans_eq (add_halves _)

theorem riemann_series {I : Type*} {f : I → ℝ → ℝ} {a : I → ℝ}
    {F : ℕ → Finset I} (ht : 0 ≤ t) (p : ∀ m, Partition (u m) (n m) t)
    (hm : MeshZero u n) (hF : Tendsto F atTop atTop)
    (hf : ∀ i, ContinuousOn (f i) (Icc 0 t))
    (ha : Summable a) (hb : ∀ i, ∀ s ∈ Icc 0 t, ‖f i s‖ ≤ a i) :
    Tendsto (fun m ↦ ∑ k ∈ Finset.range (n m), (u m (k+1) - u m k) *
      ∑ i ∈ F m, f i (u m k)) atTop (𝓝 (∫ s in (0 : ℝ)..t, ∑' i, f i s)) := by
  apply riemann (g := fun m s ↦ ∑ i ∈ F m, f i s) ht p hm (continuousOn_tsum hf ha hb)
  exact Metric.tendstoUniformlyOn_iff.mpr fun ε he ↦ hF.eventually
    (Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_tsum ha hb) ε he)

section Trace

variable {A : Type*} [CStarAlgebra A] {τ : A →ₗ[ℂ] ℂ}

private def mixed (τ : A →ₗ[ℂ] ℂ) (x y : A) : ℝ :=
  (τ (star x * y)).re + (τ (star y * x)).re

private theorem expand (τ : A →ₗ[ℂ] ℂ) (x y : A) (r : ℝ) :
    square τ ((r : ℂ) • x + y) = square τ x * (r * r) + mixed τ x y * r + square τ y := by
  simp only [square, mixed, star_add, star_smul, Complex.star_def, Complex.conj_ofReal,
    add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add, map_smul, smul_eq_mul,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

private theorem mixed_bound (ht : FaithfulTrace τ) (x y : A) :
    |mixed τ x y| ≤ Real.sqrt (4 * square τ x * square τ y) := by
  have hd : discrim (square τ x) (mixed τ x y) (square τ y) ≤ 0 :=
    discrim_le_zero fun r ↦ (expand τ x y r) ▸ ht.nonneg ((r : ℂ) • x + y)
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sub_nonpos.mp hd)

/-- Convergence in trace mean square implies convergence of the second moments.
This needs no operator norm bounds on the approximants. -/
theorem square_tendsto (ht : FaithfulTrace τ) {R : ℕ → A} {x : A}
    (h : Tendsto (fun m ↦ square τ (R m - x)) atTop (𝓝 0)) :
    Tendsto (fun m ↦ square τ (R m)) atTop (𝓝 (square τ x)) := by
  have hu := (h.const_mul (4 * square τ x)).sqrt
  rw [mul_zero, Real.sqrt_zero] at hu
  have hm : Tendsto (fun m ↦ mixed τ x (R m - x)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun _ ↦ abs_nonneg _) (fun _ ↦ mixed_bound ht _ _)
  have hh := (hm.const_add (square τ x)).add h
  rw [add_zero, add_zero] at hh
  refine hh.congr' (Eventually.of_forall fun m ↦ ?_)
  have he := expand τ x (R m - x) 1
  rw [Complex.ofReal_one, one_smul, add_sub_cancel, one_mul, mul_one, mul_one] at he
  exact he.symm

end Trace

section Scalar
variable {G J : Type*} [Group G] {a : G × J → ℝ} {F : ℕ → Finset (G × J)}
  {w : G → G → ℝ} {q : ℝ → G → ℝ} {g : G}

/-- The scalar integrand after summing over the noise labels `j`. -/
def density (w : G → G → ℝ) (q : ℝ → G → ℝ) (g : G) (t s : ℝ) : ℝ :=
  Real.exp (-(t - s) * ∑' h, w g h) *
    ∑' h, w g h * (1 - (1 - q s h) * (1 - q s (h⁻¹ * g)))

/-- Exhausting the noise labels and refining time in the same sequence gives
the integral of the loss. No uniform modulus of continuity over the group is needed. -/
theorem weighted_limit (ht : 0 ≤ t)
    (p : ∀ m, Partition (u m) (n m) t) (hm : MeshZero u n) (hF : Tendsto F atTop atTop)
    (ha : Summable a) (hn : ∀ i, 0 ≤ a i) (hw : ∀ h, ∑' j, a (h,j) = w g h)
    (hc : ∀ h, ContinuousOn (fun s ↦ q s h) (Icc 0 t))
    (hq : ∀ s ∈ Icc 0 t, ∀ h, q s h ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun m ↦ ∑ k ∈ Finset.range (n m), (u m (k+1) - u m k) *
      ∑ i ∈ F m, Real.exp (-(t - u m k) * ∑' h, w g h) * a i *
        (1 - (1 - q (u m k) i.1) * (1 - q (u m k) (i.1⁻¹ * g))))
      atTop (𝓝 (∫ s in (0 : ℝ)..t, density w q g t s)) := by
  let d (s : ℝ) := Real.exp (-(t - s) * ∑' h, w g h)
  let loss (h : G) (s : ℝ) := 1 - (1 - q s h) * (1 - q s (h⁻¹ * g))
  let f (i : G × J) (s : ℝ) := d s * a i * loss i.1 s
  have hd : ContinuousOn d (Icc 0 t) := by unfold d; fun_prop
  have hfc (i : G × J) : ContinuousOn (f i) (Icc 0 t) :=
    (hd.mul continuousOn_const).mul (continuousOn_const.sub
      ((continuousOn_const.sub (hc i.1)).mul (continuousOn_const.sub (hc (i.1⁻¹ * g)))))
  have hw0 (h : G) : 0 ≤ w g h := by rw [← hw]; exact tsum_nonneg fun j ↦ hn (h,j)
  have hb (i : G × J) (s : ℝ) (hs : s ∈ Icc 0 t) : ‖f i s‖ ≤ a i := by
    have hd0 : 0 ≤ d s := (Real.exp_pos _).le
    have hd1 : d s ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sub_nonneg.mpr hs.2)) (tsum_nonneg hw0))
    have hq' (h : G) : 1 - q s h ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (hq s hs h).2, sub_le_self _ (hq s hs h).1⟩
    have hl : loss i.1 s ∈ Icc (0 : ℝ) 1 := by
      have hx := hq' i.1
      have hy := hq' (i.1⁻¹ * g)
      exact ⟨sub_nonneg.mpr ((mul_le_of_le_one_right hx.1 hy.2).trans hx.2),
        sub_le_self _ (mul_nonneg hx.1 hy.1)⟩
    have hp := mul_nonneg hd0 (hn i)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp hl.1)]
    exact (mul_le_of_le_one_right hp hl.2).trans (mul_le_of_le_one_left (hn i) hd1)
  have he : (∫ s in (0 : ℝ)..t, ∑' i, f i s) = ∫ s in (0 : ℝ)..t, density w q g t s := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht]
    intro s hs
    have hh : Summable (fun i ↦ f i s) := Summable.of_norm_bounded ha fun i ↦ hb i s hs
    change (∑' i, f i s) = density w q g t s
    rw [hh.tsum_prod]
    change (∑' h, ∑' j, d s * a (h,j) * loss h s) = d s * ∑' h, w g h * loss h s
    rw [← tsum_mul_left]
    refine tsum_congr fun h ↦ ?_
    rw [tsum_mul_right, tsum_mul_left, hw, mul_assoc]
  rw [← he]
  exact riemann_series ht p hm hF hfc ha hb

end Scalar

section Projected

variable {G J A : Type*} [Group G] [CStarAlgebra A] {τ : A →ₗ[ℂ] ℂ}
  {S U V : ℝ → G × J → A} {W B : ℝ → StarSubalgebra ℂ A} {E : ℝ → A → A}
  {w : G → G → ℝ} {q : ℝ → G → ℝ} {g : G} {a : G × J → ℝ}

/-- Analytic approximation at one terminal time. The residual `R` is the trace
mean-square limit of the difference of the two operator sums. The scalar
identity for its trace square is a conclusion, not part of the input. -/
def Approximates (τ : A →ₗ[ℂ] ℂ) (S U V : ℝ → G × J → A) (E : ℝ → A → A)
    (a : G × J → ℝ) (r t : ℝ) (R : A) : Prop :=
  ∃ (F : ℕ → Finset (G × J)) (u : ℕ → ℕ → ℝ) (n : ℕ → ℕ) (z : ℝ → G × J → ℂ),
    Tendsto F atTop atTop ∧ (∀ m, Partition (u m) (n m) t) ∧ MeshZero u n ∧
    (∀ s ∈ Icc 0 t, ∀ i, ‖z s i‖ ^ 2 = Real.exp (-(t - s) * r) * a i) ∧
    Tendsto (fun m ↦ square τ (StepIsometry.integral (F m) S z U V (u m) (n m) -
      StepIsometry.integral (F m) S z (fun s i ↦ E s (U s i))
        (fun s i ↦ E s (V s i)) (u m) (n m) - R)) atTop (𝓝 0)

/-- One can verify the preceding residual convergence using just the
unprojected approximants if their projections are known term by term.
The deterministic part of the equation can be any element of the subalgebra. -/
theorem residual_limit (ht : FaithfulTrace τ) {D : StarSubalgebra ℂ A} {P : A → A}
    (hP : IsExpectation τ D P) {Z Z' : ℕ → A} {x d : A} (hd : d ∈ D)
    (hz : ∀ m, P (Z m) = Z' m)
    (h : Tendsto (fun m ↦ square τ (Z m - (x - d))) atTop (𝓝 0)) :
    Tendsto (fun m ↦ square τ (Z m - Z' m - (x - P x))) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ ht.nonneg _) ?_
  intro m
  let y := Z m - P (Z m) - (x - P x)
  let z := P (Z m) - P x + d
  have hmem : z ∈ D := add_mem (sub_mem (hP.mem _) (hP.mem _)) hd
  have hl : τ (star y * z) = 0 := by
    unfold y
    rw [star_sub, sub_mul, map_sub, orthogonal_left hP _ hmem, orthogonal_left hP _ hmem, sub_self]
  have hr : τ (star z * y) = 0 := by
    unfold y
    rw [mul_sub, map_sub, orthogonal_right hP _ hmem, orthogonal_right hP _ hmem, sub_self]
  have hz' : square τ (y + z) = square τ y + square τ z := by
    rw [square, star_add, add_mul, mul_add (star y) y z, mul_add (star z) y z,
      map_add, map_add, map_add, hl, hr,
      add_zero, zero_add, Complex.add_re]
    rfl
  change square τ (Z m - Z' m - (x - P x)) ≤ square τ (Z m - (x - d))
  rw [← hz, show Z m - (x - d) = y + z by unfold y z; abel, hz']
  exact le_add_of_nonneg_right (ht.nonneg _)

variable [DecidableEq G] [DecidableEq J]

/-- Equality in (3.5) for general adapted unitary coefficients. -/
theorem equation (ht : FaithfulTrace τ) (hs : StepIsometry.Increments τ W S)
    (hU : StepIsometry.Adapted W U) (hV : StepIsometry.Adapted W V)
    (hin : ∀ s ≥ 0, B s ≤ W s) (hE : ∀ s ≥ 0, IsExpectation τ (B s) (E s))
    (hu : ∀ s ≥ 0, ∀ i, U s i ∈ unitary A) (hv : ∀ s ≥ 0, ∀ i, V s i ∈ unitary A)
    (ha : Summable a) (hn : ∀ i, 0 ≤ a i) (hw : ∀ h, ∑' j, a (h,j) = w g h)
    (hc : ∀ h, ContinuousOn (fun s ↦ q s h) (Ici 0))
    (hq : ∀ s ≥ 0, ∀ h, q s h ∈ Icc (0 : ℝ) 1)
    (hx : ∀ s ≥ 0, ∀ i, square τ (E s (U s i)) = 1 - q s i.1)
    (hy : ∀ s ≥ 0, ∀ i, square τ (E s (V s i)) = 1 - q s (i.1⁻¹ * g))
    (happrox : ∀ t ≥ 0, ∃ R, square τ R = q t g ∧
      Approximates τ S U V E a (∑' h, w g h) t R) :
    Aggregate.Equation w q g := by
  intro t ht0
  obtain ⟨R, hr, F, v, N, z, hF, p, hm, hz, hlim⟩ := happrox t ht0
  have hscalar := weighted_limit ht0 p hm hF ha hn hw
    (fun h ↦ (hc h).mono Icc_subset_Ici_self) (fun s hs' ↦ hq s hs'.1)
  rw [← hr]
  apply tendsto_nhds_unique (square_tendsto ht hlim)
  refine hscalar.congr' (Eventually.of_forall fun m ↦ ?_)
  dsimp only
  rw [StepIsometry.integral_projected_square (F m) z ht hs hU hV (p m) hin hE hu hv]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hsk : v m k ∈ Icc (0 : ℝ) t :=
    ⟨(p m).nonneg k, (p m).le_end (Finset.mem_range.mp hk).le⟩
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [hz _ hsk i, hx _ hsk.1 i, hy _ hsk.1 i]

/-- Specialization to `V_h dS_{h,j} V_h* V_g`. Invariance of the trace distance
under the action supplies the second projected factor. -/
theorem equation_of_cocycle {Z : ℝ → G → A} {α : G → A ≃⋆ₐ[ℂ] A}
    (ht : FaithfulTrace τ) (hs : StepIsometry.Increments τ W S)
    (hZ : ∀ s ≥ 0, ∀ h, Z s h ∈ W s) (hu : ∀ s ≥ 0, ∀ h, Z s h ∈ unitary A)
    (hz : ∀ s ≥ 0, ∀ h k, Z s (h * k) = Z s h * α h (Z s k))
    (hin : ∀ s ≥ 0, B s ≤ W s) (hE : ∀ s ≥ 0, IsExpectation τ (B s) (E s))
    (hα : ∀ h x, τ (α h x) = τ x) (hB : ∀ s ≥ 0, ∀ h x, α h x ∈ B s ↔ x ∈ B s)
    (ha : Summable a) (hn : ∀ i, 0 ≤ a i) (hw : ∀ h, ∑' j, a (h,j) = w g h)
    (hc : ∀ h, ContinuousOn (fun s ↦ distanceSq τ (B s) (Z s h)) (Ici 0))
    (happrox : ∀ t ≥ 0, Approximates τ S (fun s i ↦ Z s i.1)
      (fun s i ↦ star (Z s i.1) * Z s g) E a (∑' h, w g h) t (Z t g - E t (Z t g))) :
    Aggregate.Equation w (fun s h ↦ distanceSq τ (B s) (Z s h)) g := by
  have hq (s : ℝ) (hs0 : 0 ≤ s) (h : G) :
      distanceSq τ (B s) (Z s h) ∈ Icc (0 : ℝ) 1 := by
    refine ⟨distanceSq_nonneg _ ht.nonneg _, ?_⟩
    rw [distanceSq_unitary (hE _ hs0) ht.nonneg ht.one (hu s hs0 h)]
    exact sub_le_self _ (ht.nonneg _)
  have hx (s : ℝ) (hs0 : 0 ≤ s) (h : G) :
      square τ (E s (Z s h)) = 1 - distanceSq τ (B s) (Z s h) := by
    rw [distanceSq_unitary (hE _ hs0) ht.nonneg ht.one (hu s hs0 h), sub_sub_cancel]
  refine equation (U := fun s i ↦ Z s i.1) (V := fun s i ↦ star (Z s i.1) * Z s g)
    ht hs (fun s h i ↦ hZ s h i.1)
    (fun s h i ↦ mul_mem (star_mem (hZ s h i.1)) (hZ s h g)) hin hE
    (fun s h i ↦ hu s h i.1)
    (fun s h i ↦ mul_mem (Unitary.star_mem (hu s h i.1)) (hu s h g))
    ha hn hw hc hq (fun s h i ↦ hx s h i.1) ?_ ?_
  · intro s hs0 i
    have h : star (Z s i.1) * Z s g = α i.1 (Z s (i.1⁻¹ * g)) := by
      have h' := hz s hs0 i.1 (i.1⁻¹ * g)
      rw [mul_inv_cancel_left] at h'
      rw [h', ← mul_assoc, (Unitary.mem_iff.mp (hu s hs0 i.1)).1, one_mul]
    dsimp only
    rw [h, expectation_invariant (hE _ hs0) ht.nonneg (α i.1) (hα _) (hB s hs0 _)]
    exact hx s hs0 _
  · exact fun t ht0 ↦ ⟨_, (distanceSq_eq (hE t ht0) ht.nonneg (Z t g)).symm, happrox t ht0⟩

end Projected
end
end Microstates.ProjectedLimit
