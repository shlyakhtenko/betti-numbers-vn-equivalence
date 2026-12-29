import CStarAbsorption.VonNeumannMonotoneLimits
import CStarAbsorption.BoundedDenseConvergence

/-! Strong limits of bounded sequences, tested on a dense orbit. -/
namespace CStarAbsorption
open Filter
open scoped Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem boundedOperators_cauchy_of_denseRange {A : Type*}
    (d : A → H) (hd : DenseRange d) (T : ℕ → H →L[ℂ] H)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ n, ‖T n‖ ≤ M)
    (hc : ∀ a, CauchySeq (fun n => T n (d a))) (x : H) :
    CauchySeq (fun n => T n x) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have hden : 0 < 8 * (M + 1) := by positivity
  obtain ⟨a, ha⟩ := hd.exists_dist_lt x (div_pos hε hden)
  have hdist : ‖x - d a‖ < ε / (8 * (M + 1)) := by
    simpa only [dist_eq_norm] using ha
  have hsmall := (lt_div_iff₀ hden).mp hdist
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hc a) (ε / 2) (by positivity)
  refine ⟨N, ?_⟩
  intro n hn m hm
  have hmid := hN n hn m hm
  have hleft := ((T n).le_opNorm (x - d a)).trans
    (mul_le_mul_of_nonneg_right (hbound n) (norm_nonneg _))
  have hright := ((T m).le_opNorm (x - d a)).trans
    (mul_le_mul_of_nonneg_right (hbound m) (norm_nonneg _))
  have htri := dist_triangle (T n x) (T n (d a)) (T m x)
  have htri' := dist_triangle (T n (d a)) (T m (d a)) (T m x)
  simp only [dist_eq_norm, ← map_sub] at hmid htri htri' ⊢
  have hright' : ‖T m (d a - x)‖ ≤ M * ‖x - d a‖ := by
    simpa only [map_sub, norm_sub_rev] using hright
  nlinarith [norm_nonneg (x - d a)]

theorem boundedOperators_exists_strong_limit {A : Type*}
    (d : A → H) (hd : DenseRange d) (T : ℕ → H →L[ℂ] H)
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ n, ‖T n‖ ≤ M)
    (hc : ∀ a, CauchySeq (fun n => T n (d a))) :
    ∃ S : H →L[ℂ] H, ‖S‖ ≤ M ∧
      ∀ x, Tendsto (fun n => T n x) atTop (𝓝 (S x)) := by
  have hex (x : H) : ∃ y, Tendsto (fun n => T n x) atTop (𝓝 y) :=
    cauchy_map_iff_exists_tendsto.mp
      (boundedOperators_cauchy_of_denseRange d hd T M hM hbound hc x)
  choose f hf using hex
  have hb : Bornology.IsBounded (Set.range T) := by
    apply isBounded_iff_forall_norm_le.mpr
    exact ⟨M, fun _ ⟨n, hn⟩ => hn ▸ hbound n⟩
  let S := ContinuousLinearMap.ofTendstoOfBoundedRange f T (tendsto_pi_nhds.mpr hf) hb
  refine ⟨S, ?_, hf⟩
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro x
  exact le_of_tendsto (hf x).norm (Eventually.of_forall fun n =>
    ((T n).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (hbound n) (norm_nonneg x)))

theorem vonNeumann_bounded_vector_cauchy_limit {A : Type*}
    (V : VonNeumannAlgebra H) (Ω : H) (R : A → H →L[ℂ] H)
    (hd : DenseRange (fun a => R a Ω)) (T : ℕ → H →L[ℂ] H)
    (hT : ∀ n, T n ∈ V)
    (hcomm : ∀ n a, T n (R a Ω) = R a (T n Ω))
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ n, ‖T n‖ ≤ M)
    (hc : CauchySeq (fun n => T n Ω)) :
    ∃ S : H →L[ℂ] H, S ∈ V ∧ ‖S‖ ≤ M ∧
      ∀ x, Tendsto (fun n => T n x) atTop (𝓝 (S x)) := by
  obtain ⟨ξ, hξ⟩ := cauchy_map_iff_exists_tendsto.mp hc
  have horbit (a : A) : CauchySeq (fun n => T n (R a Ω)) := by
    apply cauchy_map_iff_exists_tendsto.mpr
    refine ⟨R a ξ, ?_⟩
    simpa only [hcomm] using (R a).continuous.continuousAt.tendsto.comp hξ
  obtain ⟨S, hS, hlim⟩ := boundedOperators_exists_strong_limit
    (fun a => R a Ω) hd T M hM hbound horbit
  exact ⟨S, vonNeumann_strong_limit_mem V T S atTop hT hlim, hS, hlim⟩

end CStarAbsorption
