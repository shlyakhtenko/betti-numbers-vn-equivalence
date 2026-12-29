import CStarAbsorption.TrimmedPrefixes

/-! # Moment error convergence for varying finite index types -/
namespace CStarAbsorption
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def tupleRelabelEquiv (n : ℕ) (e : I ≃ J) : (Fin n → I) ≃ (Fin n → J) where
  toFun x := e ∘ x
  invFun y := e.symm ∘ y
  left_inv x := by funext i; simp
  right_inv y := by funext i; simp

omit [Fintype I] [Fintype J] in
theorem tuple_support_card_relabel (n : ℕ) (e : I ≃ J) (x : Fin n → I) :
    (Finset.univ.image (e ∘ x)).card = (Finset.univ.image x).card := by
  rw [← Finset.image_image]
  exact Finset.card_image_of_injective _ e.injective

theorem card_lowerSupport_relabel (p : ℕ) (e : I ≃ J) :
    (lowerSupportTuples (I := I) p).card = (lowerSupportTuples (I := J) p).card := by
  classical
  let E : {x : Fin (2*p) → I // (Finset.univ.image x).card < p} ≃
      {y : Fin (2*p) → J // (Finset.univ.image y).card < p} :=
    (tupleRelabelEquiv (2*p) e).subtypeEquiv (fun x => by
      change _ ↔ (Finset.univ.image (e ∘ x)).card < p
      rw [tuple_support_card_relabel])
  simpa only [Fintype.card_subtype, lowerSupportTuples] using Fintype.card_congr E

open Filter in
theorem normalized_lowerSupport_varying_tendsto_zero (A : ℕ → Type*)
    [∀ n, Fintype (A n)] [∀ n, DecidableEq (A n)] (p : ℕ)
    (hcard : Tendsto (fun n => Fintype.card (A n)) atTop atTop) :
    Tendsto (fun n => ((lowerSupportTuples (I := A n) p).card : ℝ) /
      (Fintype.card (A n) : ℝ)^p) atTop (nhds 0) := by
  have h := (normalized_smallSupport_tendsto_zero (2*p) p).comp hcard
  apply h.congr'
  apply Eventually.of_forall
  intro n
  dsimp only [Function.comp_def]
  rw [card_lowerSupport_relabel p (Fintype.equivFin (A n)), lowerSupportTuples_eq]

open Filter in
theorem normalized_moment_error_varying_tendsto_zero {G : Type*} [Group G] [DecidableEq G]
    (A : ℕ → Type*) [∀ n, Fintype (A n)] [∀ n, DecidableEq (A n)] (p : ℕ) (s : Bool)
    (z : ∀ n, A n → G) (c : ∀ n, A n → ℂ) (hc : ∀ n i, c n i * c n i = 1)
    (hcard : Tendsto (fun n => Fintype.card (A n)) atTop atTop)
    (hbalance : ∀ᶠ n in atTop, ∀ x : Fin (2*p) → A n,
      signedWordEval (z n) (alternatingWord s (List.ofFn x)) = 1 →
        ∀ j, signedDegree (alternatingWord s (List.ofFn x)) j = 0)
    (hbad : Tendsto (fun n => ((maximalNonfreeTuples p (z n)).card : ℝ) /
      (Fintype.card (A n) : ℝ)^p) atTop (nhds 0)) :
    Tendsto (fun n => ((Fintype.card (A n) : ℝ)^p)⁻¹ •
      ((∑ x : Fin (2*p) → A n, momentTupleTerm p s (z n) (c n) x) -
        (catalan p * (Fintype.card (A n)).descFactorial p : ℕ))) atTop (nhds 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hlim := ((normalized_lowerSupport_varying_tendsto_zero A p hcard).add hbad).const_mul 2
  simp only [zero_add, mul_zero] at hlim
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
  filter_upwards [hbalance] with n hn
  exact normalized_moment_error_bound p s (z n) (c n) (hc n) hn _ (by positivity)

open Filter in
theorem normalized_catalan_main_varying (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (p : ℕ) :
    Tendsto (fun n => ((N n : ℝ)^p)⁻¹ • ((catalan p * (N n).descFactorial p : ℕ) : ℂ))
      atTop (nhds (catalan p : ℂ)) := by
  have hr := ((normalized_descFactorial_tendsto_one p).comp hN).const_mul (catalan p : ℝ)
  have h := (Complex.continuous_ofReal.tendsto _).comp hr
  simpa [Function.comp_def, Complex.real_smul, div_eq_mul_inv, mul_comm, mul_left_comm,
    mul_assoc] using h

open Filter in
theorem normalized_moment_sum_varying_tendsto_catalan {G : Type*} [Group G] [DecidableEq G]
    (A : ℕ → Type*) [∀ n, Fintype (A n)] [∀ n, DecidableEq (A n)] (p : ℕ) (s : Bool)
    (z : ∀ n, A n → G) (c : ∀ n, A n → ℂ) (hc : ∀ n i, c n i * c n i = 1)
    (hcard : Tendsto (fun n => Fintype.card (A n)) atTop atTop)
    (hbalance : ∀ᶠ n in atTop, ∀ x : Fin (2*p) → A n,
      signedWordEval (z n) (alternatingWord s (List.ofFn x)) = 1 →
        ∀ j, signedDegree (alternatingWord s (List.ofFn x)) j = 0)
    (hbad : Tendsto (fun n => ((maximalNonfreeTuples p (z n)).card : ℝ) /
      (Fintype.card (A n) : ℝ)^p) atTop (nhds 0)) :
    Tendsto (fun n => ((Fintype.card (A n) : ℝ)^p)⁻¹ •
      (∑ x : Fin (2*p) → A n, momentTupleTerm p s (z n) (c n) x))
      atTop (nhds (catalan p : ℂ)) := by
  have he := normalized_moment_error_varying_tendsto_zero A p s z c hc hcard hbalance hbad
  have hm := normalized_catalan_main_varying (fun n => Fintype.card (A n)) hcard p
  simpa only [smul_sub, sub_add_cancel, zero_add] using he.add hm

open Filter Complementation in
theorem normalized_trace_power_varying_tendsto_catalan {G : Type*} [Group G] [DecidableEq G]
    (A : ℕ → Type*) [∀ n, Fintype (A n)] [∀ n, DecidableEq (A n)] (p : ℕ)
    (z : ∀ n, A n → G) (c : ∀ n, A n → ℂ)
    (hc : ∀ n i, c n i * c n i = 1) (hreal : ∀ n i, star (c n i) = c n i)
    (hcard : Tendsto (fun n => Fintype.card (A n)) atTop atTop)
    (hbalance : ∀ᶠ n in atTop, ∀ x : Fin (2*p) → A n,
      signedWordEval (z n) (alternatingWord true (List.ofFn x)) = 1 →
        ∀ j, signedDegree (alternatingWord true (List.ofFn x)) j = 0)
    (hbad : Tendsto (fun n => ((maximalNonfreeTuples p (z n)).card : ℝ) /
      (Fintype.card (A n) : ℝ)^p) atTop (nhds 0)) :
    Tendsto (fun n => ((Fintype.card (A n) : ℝ)^p)⁻¹ • groupVectorFunctionalCLM G
      (((∑ j : A n, c n j • leftRegularOperator (z n j)) *
        star (∑ j : A n, c n j • leftRegularOperator (z n j))) ^ p))
      atTop (nhds (catalan p : ℂ)) := by
  have ht := normalized_moment_sum_varying_tendsto_catalan A p true z c hc hcard hbalance hbad
  apply ht.congr'
  apply Eventually.of_forall
  intro n
  dsimp only
  rw [trace_sum_mul_star_power p (c n) (z n) (hreal n)]
  rfl

def trimmedPrefixSign (n : ℕ) (j : NonidentityPrefixIndex n) : ℂ :=
  if j.val.2 then -1 else 1

open Complementation in
noncomputable def trimmedPrefixSum {ι : Type*} (a b : ι) (M n : ℕ) :
    GroupHilbert (FreeGroup ι) →L[ℂ] GroupHilbert (FreeGroup ι) :=
  ∑ j : NonidentityPrefixIndex n,
    trimmedPrefixSign n j • leftRegularOperator (trimmedPrefixFamily a b M n j)

open Filter Complementation in
theorem trimmedPrefix_moments_tendsto_catalan {ι : Type*} [DecidableEq ι]
    (a b : ι) (hab : a ≠ b) (M : ℕ → ℕ) (hM : ∀ n, 1 < M n)
    (hlim : Tendsto M atTop atTop) (p : ℕ) :
    Tendsto (fun n : ℕ => ((2*n+1 : ℝ)^p)⁻¹ • groupVectorFunctionalCLM (FreeGroup ι)
      ((trimmedPrefixSum a b (M n) n * star (trimmedPrefixSum a b (M n) n)) ^ p))
      atTop (nhds (catalan p : ℂ)) := by
  have hc : ∀ n j, trimmedPrefixSign n j * trimmedPrefixSign n j = 1 := by
    intro n j
    unfold trimmedPrefixSign
    split_ifs <;> norm_num
  have hr : ∀ n j, star (trimmedPrefixSign n j) = trimmedPrefixSign n j := by
    intro n j
    unfold trimmedPrefixSign
    split_ifs <;> simp
  have ht := normalized_trace_power_varying_tendsto_catalan NonidentityPrefixIndex p
    (fun n => trimmedPrefixFamily a b (M n) n) trimmedPrefixSign hc hr
    card_nonidentityPrefixIndex_tendsto_atTop
    (trimmedPrefix_eventual_balance a b hab M hM hlim p true)
    (normalized_maximalNonfree_trimmed_tendsto_zero a b hab M hM p)
  simpa only [trimmedPrefixSum, card_nonidentityPrefixIndex, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one] using ht

end CStarAbsorption
