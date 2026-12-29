import CStarAbsorption.SupportRelations

/-! # A finite bound for the error in the alternating moment count -/
namespace CStarAbsorption
variable {I G : Type*} [Fintype I] [DecidableEq I] [Group G] [DecidableEq G]

noncomputable def lowerSupportTuples (p : ℕ) : Finset (Fin (2 * p) → I) := by
  classical
  exact Finset.univ.filter (fun x => (Finset.univ.image x).card < p)

noncomputable def maximalNonfreeTuples (p : ℕ) (z : I → G) : Finset (Fin (2 * p) → I) := by
  classical
  exact Finset.univ.filter (fun x => (Finset.univ.image x).card = p ∧ ¬ TupleSupportFree z x)

noncomputable def momentTupleTerm (p : ℕ) (s : Bool) (z : I → G) (c : I → ℂ)
    (x : Fin (2 * p) → I) : ℂ :=
  orderedProduct (fun i => c (x i)) *
    (if signedWordEval z (alternatingWord s (List.ofFn x)) = 1 then 1 else 0)

noncomputable def pairedTupleIndicator (p : ℕ) (s : Bool) (x : Fin (2 * p) → I) : ℂ := by
  classical
  exact if FreePairedTuple p s x then 1 else 0

theorem coefficient_norm_of_square_one (a : ℂ) (h : a * a = 1) : ‖a‖ = 1 := by
  have hn := congrArg norm h
  simp only [norm_mul, norm_one] at hn
  have hp := norm_nonneg a
  nlinarith

omit [Fintype I] [DecidableEq I] in
theorem momentTupleTerm_norm_le (p : ℕ) (s : Bool) (z : I → G) (c : I → ℂ)
    (hc : ∀ i, c i * c i = 1) (x : Fin (2 * p) → I) : ‖momentTupleTerm p s z c x‖ ≤ 1 := by
  unfold momentTupleTerm
  split_ifs
  · simpa only [mul_one] using orderedProduct_norm_le_one (2 * p) (fun i => c (x i))
      (fun i => (coefficient_norm_of_square_one _ (hc (x i))).le)
  · simp

omit [Fintype I] in
theorem pairedTupleIndicator_norm_le (p : ℕ) (s : Bool) (x : Fin (2 * p) → I) :
    ‖pairedTupleIndicator p s x‖ ≤ 1 := by
  unfold pairedTupleIndicator
  split_ifs <;> simp

theorem sum_pairedTupleIndicator (p : ℕ) (s : Bool) :
    (∑ x : Fin (2 * p) → I, pairedTupleIndicator p s x) =
      (catalan p * (Fintype.card I).descFactorial p : ℕ) := by
  classical
  simp only [pairedTupleIndicator, ← Finset.sum_filter]
  change (∑ _x ∈ freePairedTuples (I := I) p s, (1 : ℂ)) = _
  simp [card_freePairedTuples]

theorem moment_error_supported (p : ℕ) (s : Bool) (z : I → G) (c : I → ℂ)
    (hc : ∀ i, c i * c i = 1) (x : Fin (2 * p) → I)
    (hbalance : signedWordEval z (alternatingWord s (List.ofFn x)) = 1 →
      ∀ j, signedDegree (alternatingWord s (List.ofFn x)) j = 0)
    (hx : x ∉ lowerSupportTuples (I := I) p ∪ maximalNonfreeTuples p z) :
    momentTupleTerm p s z c x - pairedTupleIndicator p s x = 0 := by
  classical
  apply sub_eq_zero.mpr
  exact moment_term_agrees_outside_errors p s z c hc x hbalance
    (by simpa [lowerSupportTuples, maximalNonfreeTuples] using hx)

theorem moment_sum_error_bound (p : ℕ) (s : Bool) (z : I → G) (c : I → ℂ)
    (hc : ∀ i, c i * c i = 1)
    (hbalance : ∀ x : Fin (2 * p) → I,
      signedWordEval z (alternatingWord s (List.ofFn x)) = 1 →
        ∀ j, signedDegree (alternatingWord s (List.ofFn x)) j = 0) :
    ‖(∑ x : Fin (2 * p) → I, momentTupleTerm p s z c x) -
      (catalan p * (Fintype.card I).descFactorial p : ℕ)‖ ≤
      2 * ((lowerSupportTuples (I := I) p).card + (maximalNonfreeTuples p z).card : ℝ) := by
  classical
  let E := lowerSupportTuples (I := I) p ∪ maximalNonfreeTuples p z
  have he : (∑ x : Fin (2 * p) → I,
      (momentTupleTerm p s z c x - pairedTupleIndicator p s x)) =
      ∑ x ∈ E, (momentTupleTerm p s z c x - pairedTupleIndicator p s x) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ E)
    intro x hx hxe
    exact moment_error_supported p s z c hc x (hbalance x) hxe
  rw [← sum_pairedTupleIndicator p s, ← Finset.sum_sub_distrib, he]
  calc
    _ ≤ ∑ x ∈ E, ‖momentTupleTerm p s z c x - pairedTupleIndicator p s x‖ := norm_sum_le _ _
    _ ≤ ∑ _x ∈ E, (2 : ℝ) := by
      apply Finset.sum_le_sum
      intro x hx
      exact (norm_sub_le _ _).trans (by
        have h1 := momentTupleTerm_norm_le p s z c hc x
        have h2 := pairedTupleIndicator_norm_le p s x
        linarith)
    _ = 2 * (E.card : ℝ) := by simp [mul_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact_mod_cast Finset.card_union_le (lowerSupportTuples (I := I) p) (maximalNonfreeTuples p z)

open Complementation in
theorem trace_power_error_bound (p : ℕ) (z : I → G) (c : I → ℂ)
    (hc : ∀ i, c i * c i = 1) (hreal : ∀ i, star (c i) = c i)
    (hbalance : ∀ x : Fin (2 * p) → I,
      signedWordEval z (alternatingWord true (List.ofFn x)) = 1 →
        ∀ j, signedDegree (alternatingWord true (List.ofFn x)) j = 0) :
    ‖groupVectorFunctionalCLM G
        (((∑ j : I, c j • leftRegularOperator (z j)) *
          star (∑ j : I, c j • leftRegularOperator (z j))) ^ p) -
      (catalan p * (Fintype.card I).descFactorial p : ℕ)‖ ≤
      2 * ((lowerSupportTuples (I := I) p).card + (maximalNonfreeTuples p z).card : ℝ) := by
  rw [trace_sum_mul_star_power p c z hreal]
  exact moment_sum_error_bound p true z c hc hbalance

theorem normalized_moment_error_bound (p : ℕ) (s : Bool) (z : I → G) (c : I → ℂ)
    (hc : ∀ i, c i * c i = 1)
    (hbalance : ∀ x : Fin (2 * p) → I,
      signedWordEval z (alternatingWord s (List.ofFn x)) = 1 →
        ∀ j, signedDegree (alternatingWord s (List.ofFn x)) j = 0)
    (d : ℝ) (hd : 0 ≤ d) :
    ‖d⁻¹ • ((∑ x : Fin (2 * p) → I, momentTupleTerm p s z c x) -
      (catalan p * (Fintype.card I).descFactorial p : ℕ))‖ ≤
      2 * (((lowerSupportTuples (I := I) p).card : ℝ) / d +
        ((maximalNonfreeTuples p z).card : ℝ) / d) := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hd)]
  calc
    _ ≤ d⁻¹ * (2 * ((lowerSupportTuples (I := I) p).card +
        (maximalNonfreeTuples p z).card : ℝ)) :=
      mul_le_mul_of_nonneg_left (moment_sum_error_bound p s z c hc hbalance) (inv_nonneg.mpr hd)
    _ = _ := by ring

theorem lowerSupportTuples_eq (N p : ℕ) :
    lowerSupportTuples (I := Fin N) p = wordsWithSupportBelow N (2 * p) p := rfl

open Filter in
theorem normalized_moment_error_tendsto_zero (p : ℕ) (s : Bool)
    (z : ∀ N : ℕ, Fin N → G) (c : ∀ N : ℕ, Fin N → ℂ)
    (hc : ∀ N i, c N i * c N i = 1)
    (hbalance : ∀ᶠ N in atTop, ∀ x : Fin (2 * p) → Fin N,
      signedWordEval (z N) (alternatingWord s (List.ofFn x)) = 1 →
        ∀ j, signedDegree (alternatingWord s (List.ofFn x)) j = 0)
    (hbad : Tendsto (fun N : ℕ => ((maximalNonfreeTuples p (z N)).card : ℝ) / (N : ℝ)^p)
      atTop (nhds 0)) :
    Tendsto (fun N : ℕ => ((N : ℝ)^p)⁻¹ •
      ((∑ x : Fin (2 * p) → Fin N, momentTupleTerm p s (z N) (c N) x) -
        (catalan p * N.descFactorial p : ℕ))) atTop (nhds 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hlim := ((normalized_smallSupport_tendsto_zero (2 * p) p).add hbad).const_mul 2
  simp only [zero_add, mul_zero] at hlim
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
  filter_upwards [hbalance] with N hN
  simpa only [lowerSupportTuples_eq, Fintype.card_fin] using
    normalized_moment_error_bound p s (z N) (c N) (hc N) hN ((N : ℝ)^p) (by positivity)

end CStarAbsorption
