import Microstates.SingularDirections
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Stability of a spectral cutoff under a squared trace error

For finite-dimensional real inputs the number of singular values above a threshold
is the dimension available for a lower norm bound. Discarding the large singular
directions of the error costs at most its squared Hilbert–Schmidt norm divided
by the squared threshold gap.

In a tracial C*-algebra, the same estimate follows directly from the
operator inequalities for the two pairs of spectral projections. The
argument applies whenever these projections belong to the algebra.
-/

namespace Microstates.RankStability

open ContinuousLinearMap Module
open scoped RealInnerProductSpace

noncomputable section

section Finite

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (T Q : E →L[ℝ] F) {l : ℝ}

/-- Squared singular values with multiplicity, including zeros. -/
def singularSq : Fin (finrank ℝ E) → ℝ :=
  Q.isPositive_adjoint_comp_self.isSymmetric.eigenvalues rfl

/-- Count singular values strictly larger than a nonnegative threshold. -/
def count (l : ℝ) := Fintype.card {i // l ^ 2 < singularSq Q i}

/-- Unnormalized squared Hilbert–Schmidt norm. -/
def hsSq := LinearMap.trace ℝ E ((adjoint Q).comp Q).toLinearMap

theorem hsSq_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    hsSq Q = ∑ i, ‖Q (b i)‖ ^ 2 := by
  rw [hsSq, LinearMap.trace_eq_sum_inner _ b]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ⟪b i, adjoint Q (Q (b i))⟫ = _
  rw [Q.adjoint_inner_right, real_inner_self_eq_norm_sq]

private theorem spectral :
    ∃ b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E,
      ∀ i, adjoint Q (Q (b i)) = singularSq Q i • b i := by
  let h := Q.isPositive_adjoint_comp_self.isSymmetric
  refine ⟨h.eigenvectorBasis rfl, fun i => ?_⟩
  simpa only [RCLike.ofReal_real_eq_id, id_eq] using h.apply_eigenvectorBasis rfl i

private theorem discard (S : Submodule ℝ E)
    (b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E)
    (P : Fin (finrank ℝ E) → Prop) [DecidablePred P] :
    ∃ U : Submodule ℝ E, U ≤ S ∧ finrank ℝ S ≤ Fintype.card (Subtype P) + finrank ℝ U ∧
      ∀ x ∈ U, ∀ i, P i → ⟪b i, x⟫ = 0 := by
  let D : S →ₗ[ℝ] (Subtype P → ℝ) :=
    LinearMap.pi fun i => (innerSL ℝ (b i.val)).toLinearMap.comp S.subtype
  let f := S.subtype.comp D.ker.subtype
  refine ⟨f.range, ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact x.val.property
  · have hf : Function.Injective f := S.subtype_injective.comp D.ker.subtype_injective
    rw [LinearMap.finrank_range_of_inj hf, ← D.finrank_range_add_finrank_ker]
    apply Nat.add_le_add_right
    simpa only [Module.finrank_pi] using D.range.finrank_le
  · rintro _ ⟨x, rfl⟩ i hi
    exact congrFun (show D x.val = 0 from x.property) ⟨i, hi⟩

/-- Remove at most the count of singular values above l from any subspace. -/
theorem low_subspace (S : Submodule ℝ E) (hl : 0 ≤ l) :
    ∃ U : Submodule ℝ E, U ≤ S ∧ finrank ℝ S ≤ count Q l + finrank ℝ U ∧
      ∀ x ∈ U, ‖Q x‖ ≤ l * ‖x‖ := by
  obtain ⟨b, hb⟩ := spectral Q
  obtain ⟨U, hu, hk, hx⟩ := discard S b (fun i => l ^ 2 < singularSq Q i)
  refine ⟨U, hu, hk, fun x h => ?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← SingularDirections.expansion hb, mul_pow, ← b.sum_sq_inner_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rcases le_or_gt (singularSq Q i) (l ^ 2) with hi | hi
  · exact mul_le_mul_of_nonneg_right hi (sq_nonneg _)
  · simp [hx x h i hi]

/-- The entire open spectral interval gives a subspace with strict expansion. -/
theorem high_subspace (hl : 0 ≤ l) :
    ∃ S : Submodule ℝ E, count Q l ≤ finrank ℝ S ∧
      ∀ x ∈ S, x ≠ 0 → l * ‖x‖ < ‖Q x‖ := by
  obtain ⟨b, hb⟩ := spectral Q
  obtain ⟨S, _, hk, hx⟩ := discard ⊤ b (fun i => ¬ l ^ 2 < singularSq Q i)
  refine ⟨S, ?_, fun x h hn => ?_⟩
  · rw [finrank_top, Fintype.card_subtype_compl, Fintype.card_fin] at hk
    have hcard : count Q l ≤ finrank ℝ E := by
      simpa only [Fintype.card_fin] using
        Fintype.card_subtype_le (fun i => l ^ 2 < singularSq Q i)
    change finrank ℝ E ≤ finrank ℝ E - count Q l + finrank ℝ S at hk
    omega
  · apply (sq_lt_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [← SingularDirections.expansion hb, mul_pow, ← b.sum_sq_inner_right, Finset.mul_sum]
    apply Finset.sum_lt_sum
    · intro i _
      by_cases hi : l ^ 2 < singularSq Q i
      · exact mul_le_mul_of_nonneg_right hi.le (sq_nonneg _)
      · simp [hx x h i hi]
    · have hex : ∃ i, ⟪b i, x⟫ ≠ 0 := by
        by_contra! hz
        apply hn
        rw [← b.sum_repr x]
        simp [OrthonormalBasis.repr_apply_apply, hz]
      obtain ⟨i, hi⟩ := hex
      have ha : l ^ 2 < singularSq Q i := by_contra fun hn' => hi (hx x h i hn')
      exact ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_right ha (sq_pos_of_ne_zero hi)⟩

theorem count_ge (S : Submodule ℝ E) (hl : 0 ≤ l)
    (hS : ∀ x ∈ S, x ≠ 0 → l * ‖x‖ < ‖Q x‖) :
    finrank ℝ S ≤ count Q l := by
  obtain ⟨U, hu, hk, hx⟩ := low_subspace Q S hl
  have hz : U = ⊥ := by
    apply eq_bot_iff.mpr
    intro x h
    rw [Submodule.mem_bot]
    exact by_contra fun hn => (hS x (hu h) hn).not_ge (hx x h)
  subst U
  simpa using hk

/-- Chebyshev's bound for the counting measure of squared singular values. -/
theorem count_mul_sq_le (l : ℝ) : (count Q l : ℝ) * l ^ 2 ≤ hsSq Q := by
  obtain ⟨b, hb⟩ := spectral Q
  let P (i) := l ^ 2 < singularSq Q i
  rw [hsSq_eq_sum Q b, ← Fintype.sum_subtype_add_sum_subtype P]
  refine le_trans ?_ (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  rw [count, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  have he : ‖Q (b i.val)‖ ^ 2 = singularSq Q i.val := by
    rw [← real_inner_self_eq_norm_sq, ← Q.adjoint_inner_right, hb, real_inner_smul_right,
      real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow, mul_one]
  exact i.property.le.trans_eq he.symm

/-- The threshold gap l pays for the discarded error directions. -/
theorem count_stable (hl : 0 < l) :
    (count T (2 * l) : ℝ) - hsSq (T - Q) / l ^ 2 ≤ count Q l := by
  obtain ⟨S, hs, hS⟩ := high_subspace T (by positivity : 0 ≤ 2 * l)
  obtain ⟨U, hu, hk, hU⟩ := low_subspace (T - Q) S hl.le
  have hr : finrank ℝ U ≤ count Q l := by
    apply count_ge Q U hl.le
    intro x hx hn
    have h := norm_sub_norm_le (T x) (Q x)
    have h' := hU x hx
    rw [sub_apply] at h'
    linarith [hS x (hu hx) hn]
  have hc : (count T (2 * l) : ℝ) ≤ count (T - Q) l + (count Q l : ℝ) := by
    exact_mod_cast hs.trans (hk.trans (Nat.add_le_add_left hr _))
  have he := (le_div_iff₀ (by positivity : 0 < l ^ 2)).mpr (count_mul_sq_le (T - Q) l)
  linarith

/-- Normalized version tailored to the microstate inequality. Only the
trace error is used, with no operator norm requirement on T − Q. -/
theorem lower_subspace {l d ε : ℝ} {N : ℕ} (hl : 0 < l)
    (hT : (d + ε ^ 2 / l ^ 2) * (N : ℝ) ^ 2 ≤ count T (2 * l))
    (herr : hsSq (T - Q) ≤ ε ^ 2 * (N : ℝ) ^ 2) :
    ∃ S : Submodule ℝ E, d * (N : ℝ) ^ 2 ≤ finrank ℝ S ∧
      ∀ x ∈ S, l * ‖x‖ ≤ ‖Q x‖ := by
  obtain ⟨S, hs, hS⟩ := high_subspace Q hl.le
  refine ⟨S, ?_, fun x hx => ?_⟩
  · have hs' : (count Q l : ℝ) ≤ finrank ℝ S := by exact_mod_cast hs
    have he := div_le_div_of_nonneg_right herr (sq_nonneg l)
    rw [add_mul, div_mul_eq_mul_div] at hT
    linarith [count_stable T Q hl]
  · by_cases hn : x = 0
    · simp [hn]
    · exact (hS x hx hn).le

end Finite

section Tracial

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {τ : A →ₗ[ℝ] ℝ} (hmono : Monotone τ) (htr : ∀ x y, τ (x * y) = τ (y * x))
    {p p' q q' T Q : A} {l : ℝ}

include hmono in
private theorem left_compression (hp : IsStarProjection p) (x : A) :
    τ (star (p * x) * (p * x)) ≤ τ (star x * x) := by
  apply hmono
  simpa only [star_mul, hp.isSelfAdjoint.star_eq, ← mul_assoc,
    mul_assoc (star x) p p, hp.isIdempotentElem.eq, mul_one] using
    star_left_conjugate_le_conjugate hp.le_one x

include htr in
omit [PartialOrder A] [StarOrderedRing A] in
private theorem cycle (hp : IsStarProjection p) (x : A) :
    τ (p * x * p) = τ (x * p) := by
  rw [htr (p * x) p, ← mul_assoc, hp.isIdempotentElem.eq, htr p x]

include hmono htr in
private theorem compress (hp : IsStarProjection p) (hq : IsStarProjection q) (x : A) :
    τ (star (p * x * q) * (p * x * q)) ≤ τ (star x * x) := by
  refine le_trans ?_ (left_compression hmono hp x)
  rw [htr (star _) _, htr (star (p * x)) _]
  simpa only [star_mul, star_star, hq.isSelfAdjoint.star_eq] using
    left_compression hmono hq (star (p * x))

include hmono in
private theorem triangle (a b : A) :
    τ (star a * a) ≤ 2 * τ (star (a - b) * (a - b)) + 2 * τ (star b * b) := by
  have h := hmono (star_mul_self_nonneg (a - b - b))
  simp only [map_zero, star_sub, sub_mul, mul_sub, map_sub] at h ⊢
  linarith

include hmono htr in
private theorem one_side (hp' : IsStarProjection p') (hq : IsStarProjection q)
    (hT : (2 * l) ^ 2 • p ≤ star (p' * T) * (p' * T))
    (hQ : Q * (1 - q) * star (Q * (1 - q)) ≤ l ^ 2 • (1 - q')) :
    l ^ 2 * (2 * τ (p * (1 - q)) - τ (p' * (1 - q'))) ≤ τ (star (T - Q) * (T - Q)) := by
  have h₁ : (2 * l) ^ 2 * τ (p * (1 - q)) ≤
      τ (star (p' * T * (1 - q)) * (p' * T * (1 - q))) := by
    have ht := hmono (hq.one_sub.isSelfAdjoint.conjugate_le_conjugate hT)
    rw [mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul, cycle htr hq.one_sub] at ht
    refine ht.trans_eq ?_
    rw [star_mul (p' * T), hq.one_sub.isSelfAdjoint.star_eq]
    simp only [mul_assoc]
  have h₂ : τ (star (p' * Q * (1 - q)) * (p' * Q * (1 - q))) ≤
      l ^ 2 * τ (p' * (1 - q')) := by
    have ht := hmono (hp'.isSelfAdjoint.conjugate_le_conjugate hQ)
    rw [mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul, cycle htr hp' (1 - q'),
      htr (1 - q') p'] at ht
    refine le_trans (le_of_eq ?_) ht
    rw [htr (star _) _, mul_assoc p' Q, star_mul p', hp'.isSelfAdjoint.star_eq]
    simp only [mul_assoc]
  have h₃ := compress hmono htr hp' hq.one_sub (T - Q)
  rw [mul_sub p' T Q, sub_mul] at h₃
  linarith [triangle hmono (p' * T * (1 - q)) (p' * Q * (1 - q))]

include hmono htr in
private theorem overlap (hp : IsStarProjection p) (hq : IsStarProjection q) :
    τ p - τ q ≤ τ (p * (1 - q)) := by
  have h := hmono (hq.isSelfAdjoint.conjugate_le_conjugate hp.le_one)
  rw [cycle htr hq, mul_one, hq.isIdempotentElem.eq] at h
  rw [mul_sub, mul_one, map_sub]
  exact sub_le_sub_left h _

include hmono htr in
/-- The trace estimate needs no intersection projection. Compress the error
by the left high cut of T and the right low cut of Q, then repeat for the
adjoints. Adding twice the first inequality to the second cancels the left
overlap, so no comparison of the traces of left and right cuts is required.

The assumptions are the high and low operator bounds for the corresponding
left and right spectral cuts. No commutation between cuts of T and Q is used. -/
theorem tracial (hp : IsStarProjection p) (hp' : IsStarProjection p')
    (hq : IsStarProjection q) (hq' : IsStarProjection q')
    (hT : (2 * l) ^ 2 • p ≤ star (p' * T) * (p' * T))
    (hT' : (2 * l) ^ 2 • p' ≤ star (p * star T) * (p * star T))
    (hQ : Q * (1 - q) * star (Q * (1 - q)) ≤ l ^ 2 • (1 - q'))
    (hQ' : star Q * (1 - q') * star (star Q * (1 - q')) ≤ l ^ 2 • (1 - q))
    (hl : 0 < l) :
    τ p - τ (star (T - Q) * (T - Q)) / l ^ 2 ≤ τ q := by
  have h₁ := one_side hmono htr hp' hq hT hQ
  have h₂ := one_side hmono htr hp hq' hT' hQ'
  rw [← star_sub, star_star, htr (T - Q) _] at h₂
  have h₃ := overlap hmono htr hp hq
  rw [sub_le_comm, le_div_iff₀ (by positivity : 0 < l ^ 2)]
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_left h₃ (sq_nonneg l)]

open Filter Topology

include hmono htr in
/-- A strict trace margin for the fixed cutoff survives every sufficiently
accurate approximation. The perturbation and both of its cuts may depend on ε. -/
theorem eventually_tracial_gt (hp : IsStarProjection p) (hp' : IsStarProjection p')
    (hT : (2 * l) ^ 2 • p ≤ star (p' * T) * (p' * T))
    (hT' : (2 * l) ^ 2 • p' ≤ star (p * star T) * (p * star T))
    (hl : 0 < l) {d : ℝ} (hd : d < τ p) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Q q q' : A, IsStarProjection q → IsStarProjection q' →
      Q * (1 - q) * star (Q * (1 - q)) ≤ l ^ 2 • (1 - q') →
      star Q * (1 - q') * star (star Q * (1 - q')) ≤ l ^ 2 • (1 - q) →
      τ (star (T - Q) * (T - Q)) ≤ ε ^ 2 → d < τ q := by
  have ht : Tendsto (fun ε : ℝ => τ p - ε ^ 2 / l ^ 2) (𝓝[>] 0) (𝓝 (τ p)) := by
    have he : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := τ p)).sub ((he.pow 2).div_const (l ^ 2))
  filter_upwards [ht.eventually (lt_mem_nhds hd)] with ε hε
  intro Q q q' hq hq' hQ hQ' herr
  exact lt_of_lt_of_le hε ((sub_le_sub_left (div_le_div_of_nonneg_right herr (sq_nonneg l))
    (τ p)).trans (tracial hmono htr hp hp' hq hq' hT hT' hQ hQ' hl))

end Tracial

end

end Microstates.RankStability
