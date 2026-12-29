import Microstates.RankStability
import Microstates.GaussianPacking
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# From moments to large singular subspaces in Proposition 4.1

Approximate continuous functions on a common bounded interval by polynomials,
then use continuous minorants of the strict upper tail. Neither the limiting
measure nor the normalized empirical measures need have mass one. In particular,
for an ℓ-tuple of N × N matrices the normalization is N⁻² and the mass is ℓ.
-/

namespace Microstates.SpectralTransfer

open Filter Set MeasureTheory Topology
open scoped Polynomial

noncomputable section

section Moments

variable {J : Type*} {I : J → Type*} [∀ j, Fintype (I j)] {L : Filter J}
    {μ : Measure ℝ} [IsFiniteMeasure μ] {B t d : ℝ}
    {a : ∀ j, I j → ℝ} {w : J → ℝ}

/-- Normalized empirical moments of all nonnegative integer orders, including mass. -/
def Moments (L : Filter J) (w : J → ℝ) (a : ∀ j, I j → ℝ) (μ : Measure ℝ) : Prop :=
  ∀ k : ℕ, Tendsto (fun j => w j * ∑ i, (a j i) ^ k) L (𝓝 (∫ x, x ^ k ∂μ))

private theorem integrable {f : ℝ → ℝ} (hs : ∀ᵐ x ∂μ, x ∈ Icc 0 B)
    (hf : Continuous f) : Integrable f μ := by
  have h : IntegrableOn f (Icc 0 B) μ := hf.continuousOn.integrableOn_compact isCompact_Icc
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hs] at h

theorem Moments.polynomial (hm : Moments L w a μ) (hs : ∀ᵐ x ∂μ, x ∈ Icc 0 B)
    (p : ℝ[X]) : Tendsto (fun j => w j * ∑ i, p.eval (a j i)) L (𝓝 (∫ x, p.eval x ∂μ)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add, Finset.sum_add_distrib, mul_add,
      integral_add (integrable hs p.continuous) (integrable hs q.continuous)]
    exact hp.add hq
  | monomial k c =>
    simp only [Polynomial.eval_monomial, ← Finset.mul_sum, integral_const_mul,
      mul_left_comm _ c]
    exact (hm k).const_mul c

private theorem lower_polynomial {f : ℝ → ℝ} (hs : ∀ᵐ x ∂μ, x ∈ Icc 0 B)
    (hf : Continuous f) (hd : d < ∫ x, f x ∂μ) :
    ∃ p : ℝ[X], (∀ x ∈ Icc 0 B, p.eval x ≤ f x) ∧ d < ∫ x, p.eval x ∂μ := by
  have ht : Tendsto (fun ε : ℝ => (∫ x, f x ∂μ) - μ.real univ * (2 * ε))
      (𝓝[>] 0) (𝓝 (∫ x, f x ∂μ)) := by
    have he : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := ∫ x, f x ∂μ)).sub
      ((he.const_mul 2).const_mul (μ.real univ))
  obtain ⟨ε, hε, hsmall⟩ :=
    (eventually_mem_nhdsWithin.and (ht.eventually (lt_mem_nhds hd))).exists
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 B (fun x => f x - ε)
    (hf.sub continuous_const).continuousOn ε hε
  refine ⟨p, fun x hx => ?_, ?_⟩
  · linarith [(abs_lt.mp (hp x hx)).2]
  have hle : ∫ x, f x - 2 * ε ∂μ ≤ ∫ x, p.eval x ∂μ := by
    apply integral_mono_ae ((integrable hs hf).sub (integrable_const _))
      (integrable hs p.continuous)
    filter_upwards [hs] with x hx
    change f x - 2 * ε ≤ p.eval x
    linarith [(abs_lt.mp (hp x hx)).1]
  rw [integral_sub (integrable hs hf) (integrable_const _), integral_const, smul_eq_mul] at hle
  exact lt_of_lt_of_le hsmall hle

private theorem Moments.lower (hm : Moments L w a μ) (hs : ∀ᵐ x ∂μ, x ∈ Icc 0 B)
    (ha : ∀ᶠ j in L, ∀ i, a j i ∈ Icc 0 B) (hw : ∀ᶠ j in L, 0 ≤ w j)
    {f : ℝ → ℝ} (hf : Continuous f) (hd : d < ∫ x, f x ∂μ) :
    ∀ᶠ j in L, d < w j * ∑ i, f (a j i) := by
  obtain ⟨p, hp, h⟩ := lower_polynomial hs hf hd
  filter_upwards [ha, hw, (hm.polynomial hs p).eventually (lt_mem_nhds h)] with j hj hwj hlt
  exact lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => hp _ (hj i)) hwj)

/-- Compact spectral bounds upgrade moment convergence to convergence on
all real continuous test functions. -/
theorem Moments.test (hm : Moments L w a μ) (hs : ∀ᵐ x ∂μ, x ∈ Icc 0 B)
    (ha : ∀ᶠ j in L, ∀ i, a j i ∈ Icc 0 B) (hw : ∀ᶠ j in L, 0 ≤ w j)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun j => w j * ∑ i, f (a j i)) L (𝓝 (∫ x, f x ∂μ)) := by
  refine tendsto_order.mpr ⟨fun _ h => hm.lower hs ha hw hf h, fun d hd => ?_⟩
  have hneg : -d < ∫ x, -f x ∂μ := by rw [integral_neg]; exact neg_lt_neg hd
  simpa only [Finset.sum_neg_distrib, mul_neg, neg_lt_neg_iff] using
    hm.lower hs ha hw hf.neg hneg

/-- The cutoff tends to zero at the boundary itself, allowing an atom there. -/
def ramp (t : ℝ) (n : ℕ) (x : ℝ) := min 1 ((n : ℝ) * max 0 (x - t))

theorem ramp_continuous (t : ℝ) (n : ℕ) : Continuous (ramp t n) := by
  unfold ramp
  fun_prop

theorem ramp_integrals (t : ℝ) :
    Tendsto (fun n => ∫ x, ramp t n x ∂μ) atTop (𝓝 (μ.real (Ioi t))) := by
  rw [← integral_indicator_one measurableSet_Ioi]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (ramp_continuous t n).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · intro n
    refine ae_of_all _ fun x => ?_
    have hn : 0 ≤ ramp t n x := by unfold ramp; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    exact min_le_left _ _
  · refine ae_of_all _ fun x => ?_
    apply tendsto_const_nhds.congr'
    by_cases h : t < x
    · have hp := sub_pos.mpr h
      filter_upwards [tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop (1 / (x - t)))] with n hn
      rw [indicator_of_mem (mem_Ioi.mpr h), Pi.one_apply, ramp, max_eq_right hp.le,
        min_eq_left ((div_le_iff₀ hp).mp hn)]
    · filter_upwards with n
      simp [ramp, indicator_of_notMem (show x ∉ Ioi t from h),
        max_eq_left (sub_nonpos.mpr (le_of_not_gt h))]

/-- Strict lower mass estimates pass to a strict lower bound for the count.
This holds at the original threshold, without any continuity assumption on μ. -/
theorem Moments.eventually_count (hm : Moments L w a μ) (hs : ∀ᵐ x ∂μ, x ∈ Icc 0 B)
    (ha : ∀ᶠ j in L, ∀ i, a j i ∈ Icc 0 B) (hw : ∀ᶠ j in L, 0 ≤ w j)
    (hd : d < μ.real (Ioi t)) :
    ∀ᶠ j in L, d < w j * Fintype.card {i // t < a j i} := by
  obtain ⟨n, hn⟩ := ((ramp_integrals t).eventually (lt_mem_nhds hd)).exists
  filter_upwards [hm.lower hs ha hw (ramp_continuous t n) hn, hw] with j hj hwj
  refine hj.trans_le (mul_le_mul_of_nonneg_left ?_ hwj)
  rw [Fintype.card_subtype, ← Finset.sum_boole]
  refine Finset.sum_le_sum fun i _ => ?_
  split
  · exact min_le_left _ _
  · next h => simp [ramp, max_eq_left (sub_nonpos.mpr (le_of_not_gt h))]

end Moments

section Operators

open RankStability ContinuousLinearMap Module
open scoped RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (Q : E →L[ℝ] F)

/-- Ordinary real trace, before division by N². -/
def gramMoment (k : ℕ) : ℝ :=
  LinearMap.trace ℝ E (((adjoint Q).comp Q).toLinearMap ^ k)

private theorem spectral :
    ∃ b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E,
      ∀ i, adjoint Q (Q (b i)) = singularSq Q i • b i := by
  let h := Q.isPositive_adjoint_comp_self.isSymmetric
  refine ⟨h.eigenvectorBasis rfl, fun i => ?_⟩
  simpa only [RCLike.ofReal_real_eq_id, id_eq] using h.apply_eigenvectorBasis rfl i

theorem singularSq_mem {M : ℝ} (hQ : ‖Q‖ ≤ M) (i : Fin (finrank ℝ E)) :
    singularSq Q i ∈ Icc 0 (M ^ 2) := by
  obtain ⟨b, hb⟩ := spectral Q
  have he : ‖Q (b i)‖ ^ 2 = singularSq Q i := by
    rw [← real_inner_self_eq_norm_sq, ← Q.adjoint_inner_right, hb, real_inner_smul_right,
      real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow, mul_one]
  rw [← he]
  refine ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) ?_ _⟩
  exact (Q.le_opNorm (b i)).trans (by simpa only [b.norm_eq_one, mul_one] using hQ)

/-- The trace contains all eigenvalues with their real multiplicities. -/
theorem gramMoment_eq_sum (k : ℕ) : gramMoment Q k = ∑ i, singularSq Q i ^ k := by
  obtain ⟨b, hb⟩ := spectral Q
  let A := ((adjoint Q).comp Q).toLinearMap
  have he (i) : (A ^ k) (b i) = singularSq Q i ^ k • b i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul,
        show A (b i) = singularSq Q i • b i from hb i, smul_smul, pow_succ]
  change LinearMap.trace ℝ E (A ^ k) = _
  rw [LinearMap.trace_eq_sum_inner _ b]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [he, real_inner_smul_right, real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow, mul_one]

end Operators

section Microstates

open MatrixTuple MicrostateProfile GaussianPacking RankStability
open scoped Matrix.Norms.L2Operator

variable {n ℓ : ℕ} {A : Type*} [Semiring A] [Algebra ℂ A]
    (τ : A →ₗ[ℂ] ℂ) (X : Fin n → A) (R : ℝ)

/-- Along this filter the matrix size tends to infinity and the moment
conditions become arbitrarily accurate, uniformly over the microstates. -/
def accurate : Filter (Σ N, Space n N) where
  sets := {U | ∃ i, ∀ᶠ N in atTop, ∀ x ∈ microstates τ X R i N, (⟨N, x⟩ : Σ N, Space n N) ∈ U}
  univ_sets := ⟨Classical.arbitrary Tolerance, Eventually.of_forall fun _ _ _ => trivial⟩
  sets_of_superset := by
    rintro U V ⟨i, hi⟩ h
    exact ⟨i, hi.mono fun N hN x hx => h (hN x hx)⟩
  inter_sets := by
    rintro U V ⟨i, hi⟩ ⟨j, hj⟩
    obtain ⟨k, hk⟩ := common_refinement τ X R i j
    exact ⟨k, (hi.and hj).mono fun N hN x hx =>
      ⟨hN.1 x (hk N hx).1, hN.2 x (hk N hx).2⟩⟩

theorem eventually_accurate {P : (Σ N, Space n N) → Prop} :
    (∀ᶠ z in accurate τ X R, P z) ↔
      ∃ i, ∀ᶠ N in atTop, ∀ x ∈ microstates τ X R i N, P ⟨N, x⟩ := Iff.rfl

theorem size_tendsto : Tendsto Sigma.fst (accurate τ X R) atTop := by
  refine tendsto_atTop.mpr fun m => (eventually_accurate τ X R).mpr ?_
  exact ⟨Classical.arbitrary Tolerance, (eventually_ge_atTop m).mono fun _ h _ _ => h⟩

theorem accurate_neBot (hne : Approximable τ X R) : (accurate τ X R).NeBot := by
  refine Filter.neBot_iff.mpr fun h => ?_
  have hf : ∀ᶠ _ in accurate τ X R, False := by simp [h]
  obtain ⟨i, hi⟩ := (eventually_accurate τ X R).mp hf
  obtain ⟨N, ⟨x, hx⟩, hN⟩ := ((hne i).and_eventually hi).exists
  exact hN x hx

theorem cutoff : ∀ᶠ z in accurate τ X R, ∀ i, ‖MatrixTuple.matrix z.2 i‖ ≤ R :=
  (eventually_accurate τ X R).mpr
    ⟨Classical.arbitrary Tolerance, Eventually.of_forall fun _ _ hx => hx.1⟩

/-- Convergence for any word in X, including the empty word. -/
theorem word_tendsto (hτ : τ 1 = 1) (p : List (Fin n)) :
    Tendsto (fun z => tr (word (MatrixTuple.matrix z.2) p)) (accurate τ X R) (𝓝 (τ (word X p))) := by
  rcases p with _ | ⟨a, p⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [(size_tendsto τ X R).eventually (eventually_gt_atTop 0)] with z hz
    simp only [word_nil, hτ, tr, Matrix.trace_one, Fintype.card_fin]
    exact (div_self (by exact_mod_cast (show 0 < z.1 from hz).ne')).symm
  · refine Metric.tendsto_nhds.mpr fun ε hε => (eventually_accurate τ X R).mpr ?_
    refine ⟨⟨(a :: p).length, ε, hε⟩, Eventually.of_forall fun N x hx => ?_⟩
    rw [dist_eq_norm]
    exact hx.2 _ (by simp) le_rfl

/-- Convergence of the normalized traces of powers of Qₓ†Qₓ. -/
def GramMoments (Q : Family n ℓ) (μ : Measure ℝ) : Prop :=
  ∀ k : ℕ, Tendsto (fun z => gramMoment (Q z.1 z.2) k / (z.1 : ℝ) ^ 2)
    (accurate τ X R) (𝓝 (∫ t, t ^ k ∂μ))

variable {τ X R} {Q : Family n ℓ} {μ : Measure ℝ} [IsFiniteMeasure μ] {M d l : ℝ}

/-- An eigenvalue count uniform over all sufficiently good input microstates. -/
theorem count_lower (hm : GramMoments τ X R Q μ) (hs : ∀ᵐ t ∂μ, t ∈ Icc 0 (M ^ 2))
    (hq : ∀ᶠ z in accurate τ X R, ‖Q z.1 z.2‖ ≤ M) (hd : d < μ.real (Ioi (l ^ 2))) :
    ∀ᶠ z in accurate τ X R, d * (z.1 : ℝ) ^ 2 < count (Q z.1 z.2) l := by
  have ha : Moments (accurate τ X R) (fun z => ((z.1 : ℝ) ^ 2)⁻¹)
      (fun z => singularSq (Q z.1 z.2)) μ := by
    intro k
    simpa only [gramMoment_eq_sum, div_eq_inv_mul] using hm k
  have hb := ha.eventually_count hs (hq.mono fun z hz => singularSq_mem _ hz)
    (Eventually.of_forall fun _ => by positivity) hd
  filter_upwards [hb, (size_tendsto τ X R).eventually (eventually_gt_atTop 0)] with z hz hn
  have hn' : 0 < z.1 := hn
  rw [← div_eq_inv_mul, lt_div_iff₀ (by positivity : 0 < (z.1 : ℝ) ^ 2)] at hz
  exact hz

/-- The spectral input to the Gaussian packing argument follows from
normalized trace moment convergence and a fixed operator bound. -/
theorem lower_subspaces (hm : GramMoments τ X R Q μ) (hs : ∀ᵐ t ∂μ, t ∈ Icc 0 (M ^ 2))
    (hq : ∀ᶠ z in accurate τ X R, ‖Q z.1 z.2‖ ≤ M) (hl : 0 ≤ l)
    (hd : d < μ.real (Ioi (l ^ 2))) :
    LowerSubspaces τ X R Q d l := by
  obtain ⟨i, hi⟩ := (eventually_accurate τ X R).mp (count_lower hm hs hq hd)
  refine ⟨i, hi.mono fun N hN x hx => ?_⟩
  obtain ⟨S, hS, hnorm⟩ := high_subspace (Q N x) hl
  refine ⟨S, (hN x hx).le.trans (Nat.cast_le.mpr hS), fun u hu => ?_⟩
  by_cases hn : u = 0
  · simp [hn]
  exact (hnorm u hu hn).le

end Microstates

end

end Microstates.SpectralTransfer
