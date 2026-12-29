import CStarAbsorption.PrefixIdentityExpansion

/-! # Negligible moments of shorter signed words -/
namespace CStarAbsorption

noncomputable def shortSupportTuples (I : Type*) [Fintype I] [DecidableEq I]
    (L p : ℕ) : Finset (Fin L → I) := by
  classical
  exact Finset.univ.filter (fun x => (Finset.univ.image x).card < p)

theorem card_shortSupport_relabel {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (L p : ℕ) (e : I ≃ J) :
    (shortSupportTuples I L p).card = (shortSupportTuples J L p).card := by
  classical
  let E := (tupleRelabelEquiv L e).subtypeEquiv (p := fun x => (Finset.univ.image x).card < p)
    (q := fun x => (Finset.univ.image x).card < p) (fun x => by
      change _ ↔ (Finset.univ.image (e ∘ x)).card < p
      rw [tuple_support_card_relabel])
  simpa only [Fintype.card_subtype, shortSupportTuples] using Fintype.card_congr E

open Filter in
theorem normalized_shortSupport_varying_tendsto_zero (A : ℕ → Type*)
    [∀ n, Fintype (A n)] [∀ n, DecidableEq (A n)] (L p : ℕ)
    (hcard : Tendsto (fun n => Fintype.card (A n)) atTop atTop) :
    Tendsto (fun n => ((shortSupportTuples (A n) L p).card : ℝ) /
      (Fintype.card (A n) : ℝ)^p) atTop (nhds 0) := by
  have h := (normalized_smallSupport_tendsto_zero L p).comp hcard
  apply h.congr'
  apply Eventually.of_forall
  intro n
  dsimp only [Function.comp_def]
  rw [card_shortSupport_relabel L p (Fintype.equivFin (A n))]
  rfl

theorem signed_tuple_support_bound {I : Type*} [DecidableEq I] (L : ℕ)
    (x : Fin L → I) (sign : Fin L → Bool)
    (hb : ∀ j, signedDegree (List.ofFn (fun i => (x i, sign i))) j = 0) :
    2 * (Finset.univ.image x).card ≤ L := by
  have h := balanced_support_bound _ hb
  simpa only [List.map_ofFn, ← Fin.univ_image_def, List.length_ofFn] using h

open Filter in
theorem normalized_supported_sum_varying_tendsto_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℕ → Type*) [∀ n, Fintype (A n)] [∀ n, DecidableEq (A n)]
    (L p : ℕ) (w : ∀ n, (Fin L → A n) → E)
    (hw : ∀ n x, ‖w n x‖ ≤ 1)
    (hcard : Tendsto (fun n => Fintype.card (A n)) atTop atTop)
    (hs : ∀ᶠ n in atTop, ∀ x, p ≤ (Finset.univ.image x).card → w n x = 0) :
    Tendsto (fun n => ((Fintype.card (A n) : ℝ)^p)⁻¹ • ∑ x, w n x)
      atTop (nhds 0) := by
  classical
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _
    (normalized_shortSupport_varying_tendsto_zero A L p hcard)
  filter_upwards [hs] with n hn
  have he : ∑ x, w n x = ∑ x ∈ shortSupportTuples (A n) L p, w n x := by
    symm
    exact Finset.sum_subset (Finset.filter_subset _ _) (fun x _ hx =>
      hn x (Nat.le_of_not_gt (by simpa [shortSupportTuples] using hx)))
  rw [he]
  exact normalized_sum_norm_le_card _ _ (fun x _ => hw n x) _ (by positivity)

open Filter Complementation in
theorem normalized_short_signed_trace_tendsto_zero
    {G : Type*} [Group G] [DecidableEq G]
    (A : ℕ → Type*) [∀ n, Fintype (A n)] [∀ n, DecidableEq (A n)]
    (L p : ℕ) (hL : L < 2*p) (sign : Fin L → Bool)
    (z : ∀ n, A n → G) (c : ∀ n, Fin L → A n → ℂ)
    (hc : ∀ n i j, ‖c n i j‖ ≤ 1)
    (hcard : Tendsto (fun n => Fintype.card (A n)) atTop atTop)
    (hb : ∀ᶠ n in atTop, ∀ x : Fin L → A n,
      signedWordEval (z n) (List.ofFn (fun i => (x i, sign i))) = 1 →
        ∀ j, signedDegree (List.ofFn (fun i => (x i, sign i))) j = 0) :
    Tendsto (fun n => ((Fintype.card (A n) : ℝ)^p)⁻¹ •
      groupVectorFunctionalCLM G (orderedProduct (fun i => ∑ j : A n,
        c n i j • leftRegularOperator (if sign i then z n j else (z n j)⁻¹))))
      atTop (nhds 0) := by
  classical
  simp_rw [trace_orderedProduct_sum_regular]
  apply normalized_supported_sum_varying_tendsto_zero A L p
  · intro n x
    split_ifs
    · simpa only [mul_one] using orderedProduct_norm_le_one L _ (fun i => hc n i (x i))
    · simp
  · exact hcard
  · filter_upwards [hb] with n hn
    intro x hx
    split_ifs with hr
    · have hd := hn x ((signedWordEval_ofFn (z n) L x sign).trans hr)
      have hs := signed_tuple_support_bound L x sign hd
      omega
    · simp

open Filter Complementation in
theorem trimmedPrefix_short_moments_tendsto_zero {ι : Type*} [DecidableEq ι]
    (a b : ι) (hab : a ≠ b) (M : ℕ → ℕ) (hM : ∀ n, 1 < M n)
    (hlim : Tendsto M atTop atTop) (L p : ℕ) (hL : L < 2*p)
    (sign : Fin L → Bool) :
    Tendsto (fun n : ℕ => ((2*n+1 : ℝ)^p)⁻¹ • groupVectorFunctionalCLM (FreeGroup ι)
      (orderedProduct (fun i => if sign i then trimmedPrefixSum a b (M n) n
        else star (trimmedPrefixSum a b (M n) n)))) atTop (nhds 0) := by
  have hc : ∀ n i j, ‖(fun (_ : Fin L) => trimmedPrefixSign n) i j‖ ≤ 1 := by
    intro n i j
    dsimp only [trimmedPrefixSign]
    split_ifs <;> simp
  have hb : ∀ᶠ n in atTop, ∀ x : Fin L → NonidentityPrefixIndex n,
      signedWordEval (trimmedPrefixFamily a b (M n) n)
        (List.ofFn (fun i => (x i, sign i))) = 1 →
        ∀ j, signedDegree (List.ofFn (fun i => (x i, sign i))) j = 0 := by
    filter_upwards [hlim.eventually (eventually_gt_atTop L)] with n hn
    intro x hx
    exact trimmedPrefix_short_relation_degrees a b hab (M n) n (hM n) _
      (by simpa only [List.length_ofFn] using hn) hx
  have ht := normalized_short_signed_trace_tendsto_zero NonidentityPrefixIndex L p hL sign
    (fun n => trimmedPrefixFamily a b (M n) n) (fun n _ => trimmedPrefixSign n) hc
    card_nonidentityPrefixIndex_tendsto_atTop hb
  have hr : ∀ n j, star (trimmedPrefixSign n j) = trimmedPrefixSign n j := by
    intro n j
    dsimp only [trimmedPrefixSign]
    split_ifs <;> simp
  apply ht.congr'
  apply Eventually.of_forall
  intro n
  dsimp only
  simp only [card_nonidentityPrefixIndex, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one]
  congr 2
  congr 1
  funext i
  cases h : sign i <;> simp [trimmedPrefixSum, star_sum, star_smul, hr,
    ContinuousLinearMap.star_eq_adjoint, leftRegularOperator_adjoint]

open Filter Complementation in
theorem trimmedPrefix_short_moments_original_normalization {ι : Type*} [DecidableEq ι]
    (a b : ι) (hab : a ≠ b) (M : ℕ → ℕ) (hM : ∀ n, 1 < M n)
    (hlim : Tendsto M atTop atTop) (L p : ℕ) (hL : L < 2*p)
    (sign : Fin L → Bool) :
    Tendsto (fun n : ℕ => ((2*(n+1) : ℝ)^p)⁻¹ • groupVectorFunctionalCLM (FreeGroup ι)
      (orderedProduct (fun i => if sign i then trimmedPrefixSum a b (M n) n
        else star (trimmedPrefixSum a b (M n) n)))) atTop (nhds 0) := by
  have h := (prefix_normalization_ratio_tendsto_one.pow p).smul
    (trimmedPrefix_short_moments_tendsto_zero a b hab M hM hlim L p hL sign)
  simp only [smul_zero] at h
  apply h.congr'
  apply Eventually.of_forall
  intro n
  dsimp only
  rw [smul_smul]
  congr 1
  have hn : (2*(n : ℝ)+1) ≠ 0 := by positivity
  rw [div_pow]
  field_simp

theorem orderedProduct_mask_get {R : Type*} [Monoid R] (n : ℕ)
    (mask : Fin n → Bool) (f : Fin n → R) :
    orderedProduct (fun i => if mask i then f i else 1) =
      orderedProduct (fun i => f (((List.finRange n).filter mask).get i)) := by
  rw [orderedProduct_mask_filter]
  have h := congrArg (fun l => (l.map f).prod)
    (List.ofFn_get (l := (List.finRange n).filter mask))
  simpa only [List.map_ofFn, orderedProduct] using h.symm

open Filter Complementation in
theorem trimmedPrefix_mask_trace_tendsto_zero {ι : Type*} [DecidableEq ι]
    (a b : ι) (hab : a ≠ b) (M : ℕ → ℕ) (hM : ∀ n, 1 < M n)
    (hlim : Tendsto M atTop atTop) (p : ℕ)
    (mask : Fin (2*p) → Bool) (hm : mask ≠ fun _ => true) :
    Tendsto (fun n : ℕ => ((2*(n+1) : ℝ)^p)⁻¹ • groupVectorFunctionalCLM (FreeGroup ι)
      (orderedProduct (fun i => if mask i then
        (if signAfter i.val true then trimmedPrefixSum a b (M n) n
          else star (trimmedPrefixSum a b (M n) n)) else 1))) atTop (nhds 0) := by
  simp_rw [orderedProduct_mask_get]
  exact trimmedPrefix_short_moments_original_normalization a b hab M hM hlim _ p
    (nontrivial_mask_length_lt (2*p) mask hm)
    (fun i => signAfter (((List.finRange (2*p)).filter mask).get i).val true)

open Filter Complementation in
theorem fullPrefix_moments_tendsto_catalan {ι : Type*} [DecidableEq ι]
    (a b : ι) (hab : a ≠ b) (M : ℕ → ℕ) (hM : ∀ n, 1 < M n)
    (hlim : Tendsto M atTop atTop) (p : ℕ) :
    Tendsto (fun n : ℕ => ((2*(n+1) : ℝ)^p)⁻¹ • groupVectorFunctionalCLM (FreeGroup ι)
      ((fullPrefixSum a b (M n) n * star (fullPrefixSum a b (M n) n))^p))
      atTop (nhds (catalan p : ℂ)) := by
  classical
  simp_rw [fullPrefix_trace_expansion, smul_add, Finset.smul_sum]
  have hs := tendsto_finsetSum
    (Finset.univ : Finset {b : Fin (2*p) → Bool // b ≠ fun _ => true})
    (fun mask _ => trimmedPrefix_mask_trace_tendsto_zero a b hab M hM hlim p
      mask.val mask.property)
  simpa only [Finset.sum_const_zero, add_zero] using
    (trimmedPrefix_moments_original_normalization a b hab M hM hlim p).add hs

end CStarAbsorption
