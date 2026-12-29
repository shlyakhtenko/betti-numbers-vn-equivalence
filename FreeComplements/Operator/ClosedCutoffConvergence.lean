import FreeComplements.Operator.ClosedCutoffKernel

/-! # F02: spectral cutoffs converge strongly to the kernel projection -/

namespace FreeComplements
open CStarAbsorption Filter
open scoped Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem closedCutoffLimit_identify_zero {ι : Type*} (l : Filter ι) [l.NeBot]
    (X : H →L[ℂ] H) (hX : 0 ≤ X) (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i)
    (ht0 : Tendsto t l (𝓝 0)) (S : H →L[ℂ] H)
    (hS : ∀ x, Tendsto (fun i => closedCutoffLimit X (t i) x) l (𝓝 (S x))) :
    S = closedCutoffLimit X 0 := by
  have hp : 0 ≤ S := strong_limit_nonneg _ _ l
    (Eventually.of_forall fun i => (closedCutoffLimit_spec X (t i)).1) hS
  have hprod : ∀ x, Tendsto (fun i => (X * closedCutoffLimit X (t i)) x)
      l (𝓝 ((X * S) x)) := fun x => X.continuous.continuousAt.tendsto.comp (hS x)
  have hpos : 0 ≤ X * S := strong_limit_nonneg _ _ l
    (Eventually.of_forall fun i => Commute.mul_nonneg hX
      (closedCutoffLimit_spec X (t i)).1 (closedCutoffLimit_commute X (t i)).symm) hprod
  have hneg : 0 ≤ -(X * S) := by
    apply strong_limit_nonneg (fun i => t i • closedCutoffLimit X (t i) -
      X * closedCutoffLimit X (t i)) _ l
      (Eventually.of_forall fun i => sub_nonneg.mpr (closedCutoffLimit_mul_upper X hX (t i)))
    intro x
    simpa only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.neg_apply, zero_smul, zero_sub] using
      (ht0.smul (hS x)).sub (hprod x)
  have hz : X * S = 0 := le_antisymm (neg_nonneg.mp hneg) hpos
  have hfix (x : H) (hx : X x = 0) : S x = x := by
    have hv := hS x
    simp only [closedCutoffLimit_fixes_kernel_nonneg X hX (ht _) x hx] at hv
    exact tendsto_nhds_unique hv tendsto_const_nhds
  rw [closedCutoffLimit_zero_eq_kernelProjection X hX]
  apply ContinuousLinearMap.ext
  intro x
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact congrArg (fun T : H →L[ℂ] H => T x) hz
  · intro y hy
    have hs : S.adjoint = S := (IsSelfAdjoint.of_nonneg hp).star_eq
    rw [inner_sub_left, ← S.adjoint_inner_right, hs, hfix y hy, sub_self]

theorem closedCutoffLimit_antitone_tendsto_zero (X : H →L[ℂ] H) (hX : 0 ≤ X)
    (t : ℕ → ℝ) (ht : ∀ j, 0 ≤ t j) (hm : Antitone t)
    (ht0 : Tendsto t atTop (𝓝 0)) (x : H) :
    Tendsto (fun j => closedCutoffLimit X (t j) x) atTop (𝓝 (closedCutoffLimit X 0 x)) := by
  obtain ⟨S, _, _, hS⟩ := positive_antitone_sequence_limit
    (fun j => closedCutoffLimit X (t j)) 1
    (fun j => (closedCutoffLimit_spec X (t j)).1)
    (fun _ _ hij => closedCutoffLimit_threshold_mono X (hm hij))
    (fun j => by simpa only [one_smul] using (closedCutoffLimit_spec X (t j)).2.1)
  have heq := closedCutoffLimit_identify_zero atTop X hX t ht ht0 S hS
  simpa only [heq] using hS x

theorem closedCutoffLimit_reciprocal_tendsto_zero (X : H →L[ℂ] H) (hX : 0 ≤ X) (x : H) :
    Tendsto (fun j : ℕ => closedCutoffLimit X (1 / ((j : ℝ) + 1)) x)
      atTop (𝓝 (closedCutoffLimit X 0 x)) := by
  apply closedCutoffLimit_antitone_tendsto_zero X hX
  · intro j
    positivity
  · intro i j hij
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  · exact tendsto_one_div_add_atTop_nhds_zero_nat

theorem closedCutoffLimit_difference_sq_le (X : H →L[ℂ] H) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (x : H) :
    ‖(closedCutoffLimit X s - closedCutoffLimit X 0) x‖ ^ 2 ≤
      (inner ℂ ((closedCutoffLimit X t - closedCutoffLimit X 0) x) x).re := by
  let A := closedCutoffLimit X s - closedCutoffLimit X 0
  have hp : 0 ≤ A := sub_nonneg.mpr (closedCutoffLimit_threshold_mono X hs)
  have hb : A ≤ 1 := (sub_le_self _ (closedCutoffLimit_spec X 0).1).trans
    (closedCutoffLimit_spec X s).2.1
  have hn : ‖A‖ ≤ 1 := (CStarAlgebra.norm_le_norm_of_nonneg_of_le hp hb).trans
    ContinuousLinearMap.norm_id_le
  have hq : 0 ≤ (inner ℂ (A x) x).re := by
    simpa only [ContinuousLinearMap.zero_apply, inner_zero_left, Complex.zero_re] using
      operator_quadraticForm_mono 0 A hp x
  have h := (positiveOperator_norm_apply_sq_le A hp x).trans
    (mul_le_mul_of_nonneg_right hn hq)
  rw [one_mul] at h
  exact h.trans
    (operator_quadraticForm_mono A _ (sub_le_sub_right
      (closedCutoffLimit_threshold_mono X hst) _) x)

theorem closedCutoffLimit_tendsto_zero (X : H →L[ℂ] H) (hX : 0 ≤ X) (x : H) :
    Tendsto (fun t => closedCutoffLimit X t x) (𝓝[Set.Ici 0] 0)
      (𝓝 (closedCutoffLimit X 0 x)) := by
  have hq : Tendsto (fun j : ℕ =>
      (inner ℂ ((closedCutoffLimit X (1 / ((j : ℝ) + 1)) -
        closedCutoffLimit X 0) x) x).re) atTop (𝓝 0) := by
    simpa only [ContinuousLinearMap.sub_apply, sub_self, inner_zero_left, Complex.zero_re]
      using (Complex.continuous_re.tendsto _).comp
        (((closedCutoffLimit_reciprocal_tendsto_zero X hX x).sub
          (tendsto_const_nhds (x := closedCutoffLimit X 0 x))).inner
          (𝕜 := ℂ) (tendsto_const_nhds (x := x)))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨j, hj⟩ := ((tendsto_order.mp hq).2 (ε ^ 2) (sq_pos_of_pos hε)).exists
  have hjpos : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hjpos)] with t ht htj
  have hb := (closedCutoffLimit_difference_sq_le X ht htj.le x).trans_lt hj
  simpa only [dist_eq_norm, ContinuousLinearMap.sub_apply] using
    (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hb

theorem closedCutoffLimit_tendsto_zero_of_injective (X : H →L[ℂ] H) (hX : 0 ≤ X)
    (hi : Function.Injective X) (x : H) :
    Tendsto (fun t => closedCutoffLimit X t x) (𝓝[Set.Ici 0] 0) (𝓝 0) := by
  simpa only [closedCutoffLimit_zero_of_injective X hX hi,
    ContinuousLinearMap.zero_apply] using closedCutoffLimit_tendsto_zero X hX x

theorem closedCutoffLimit_vector_functional_tendsto (X : H →L[ℂ] H) (hX : 0 ≤ X)
    (Ω : H) : Tendsto (fun t => inner ℂ Ω (closedCutoffLimit X t Ω)) (𝓝[Set.Ici 0] 0)
      (𝓝 (inner ℂ Ω (closedCutoffLimit X 0 Ω))) :=
  tendsto_const_nhds.inner (𝕜 := ℂ) (closedCutoffLimit_tendsto_zero X hX Ω)

theorem closedCutoffLimit_vector_functional_tendsto_zero (X : H →L[ℂ] H) (hX : 0 ≤ X)
    (hi : Function.Injective X) (Ω : H) :
    Tendsto (fun t => inner ℂ Ω (closedCutoffLimit X t Ω)) (𝓝[Set.Ici 0] 0) (𝓝 0) := by
  simpa only [closedCutoffLimit_zero_of_injective X hX hi,
    ContinuousLinearMap.zero_apply, inner_zero_right] using
    closedCutoffLimit_vector_functional_tendsto X hX Ω

theorem closedCutoffLimit_antitone_normal_functional (V : VonNeumannAlgebra H)
    (τ : V.toStarSubalgebra →ₗ[ℂ] ℂ)
    (hnormal : ∀ (U : ℕ → V.toStarSubalgebra) (S : V.toStarSubalgebra),
      (∀ j, 0 ≤ U j) → Monotone U → IsLUB (Set.range U) S →
        Tendsto (fun j => τ (U j)) atTop (𝓝 (τ S)))
    (X : H →L[ℂ] H) (hX : 0 ≤ X) (hmem : X ∈ V)
    (t : ℕ → ℝ) (ht : ∀ j, 0 ≤ t j) (hm : Antitone t)
    (ht0 : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun j => τ ⟨closedCutoffLimit X (t j), closedCutoffLimit_mem V X hmem (t j)⟩)
      atTop (𝓝 (τ ⟨closedCutoffLimit X 0, closedCutoffLimit_mem V X hmem 0⟩)) := by
  let T (j : ℕ) : V.toStarSubalgebra :=
    ⟨closedCutoffLimit X (t j), closedCutoffLimit_mem V X hmem (t j)⟩
  obtain ⟨S, _, _, hS, hτ⟩ := vonNeumann_antitone_normal_functional_limit V τ hnormal T 1
    (fun j => (closedCutoffLimit_spec X (t j)).1)
    (fun _ _ hij => closedCutoffLimit_threshold_mono X (hm hij))
    (fun j => by simpa only [one_smul] using (closedCutoffLimit_spec X (t j)).2.1)
  have heq : S = ⟨closedCutoffLimit X 0, closedCutoffLimit_mem V X hmem 0⟩ :=
    Subtype.ext (closedCutoffLimit_identify_zero atTop X hX t ht ht0 S.val hS)
  simpa only [heq] using hτ

end FreeComplements
