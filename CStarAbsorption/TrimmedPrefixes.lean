import CStarAbsorption.NonfreeSupportCounting

/-! # Removing the identity prefix before applying degree balance -/
namespace CStarAbsorption
variable {I J ι : Type*}

abbrev NonidentityPrefixIndex (n : ℕ) := {j : Fin (n + 1) × Bool // j ≠ (0, false)}

def trimmedPrefixFamily (a b : ι) (M n : ℕ) (j : NonidentityPrefixIndex n) : FreeGroup ι :=
  specialPrefixLetter a b M n j.val

theorem card_nonidentityPrefixIndex (n : ℕ) : Fintype.card (NonidentityPrefixIndex n) = 2*n+1 := by
  have h := Fintype.card_subtype_compl (fun j : Fin (n + 1) × Bool => j = (0,false))
  simp only [Fintype.card_subtype_eq, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h
  change Fintype.card {j : Fin (n + 1) × Bool // ¬ j = (0,false)} = _
  omega

theorem signedDegree_relabel_injective (f : J → I) (hf : Function.Injective f)
    (l : List (J × Bool)) (j : J) :
    signedDegree (l.map (fun a => (f a.1,a.2))) (f j) = signedDegree l j := by
  classical
  simp [signedDegree, List.map_map, Function.comp_def, hf.eq_iff]

theorem trimmedPrefix_short_relation_degrees (a b : ι) (hab : a ≠ b) (M n : ℕ)
    (hM : 1 < M) (l : List (NonidentityPrefixIndex n × Bool)) (hlen : l.length < M)
    (hrel : signedWordEval (trimmedPrefixFamily a b M n) l = 1) :
    ∀ j, signedDegree l j = 0 := by
  let l' := l.map (fun x => (x.1.val,x.2))
  have hz : ∀ x ∈ l', x.1 ≠ (0,false) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact y.1.property
  have hl : l'.length < M := by simpa [l'] using hlen
  have hr : signedWordEval (specialPrefixLetter a b M n) l' = 1 := by
    rw [signedWordEval_relabel]
    exact hrel
  have h := specialPrefix_short_relation_degrees a b hab M n hM l' hz hl hr
  intro j
  rw [← signedDegree_relabel_injective Subtype.val Subtype.val_injective l j]
  exact h j.val

theorem trimmedPrefixFamily_eq (a b : ι) (M n : ℕ) :
    trimmedPrefixFamily a b M n = prefixLabelFamily a b M (n + 1) ∘ Subtype.val := by
  funext j
  cases h : j.val.2 <;> simp [trimmedPrefixFamily, specialPrefixLetter, prefixLabelFamily, h]

open Filter in
theorem trimmedPrefix_eventual_balance (a b : ι) (hab : a ≠ b)
    (M : ℕ → ℕ) (hM : ∀ n, 1 < M n) (hlim : Tendsto M atTop atTop) (p : ℕ) (s : Bool) :
    ∀ᶠ n in atTop, ∀ x : Fin (2 * p) → NonidentityPrefixIndex n,
      signedWordEval (trimmedPrefixFamily a b (M n) n) (alternatingWord s (List.ofFn x)) = 1 →
        ∀ j, signedDegree (alternatingWord s (List.ofFn x)) j = 0 := by
  filter_upwards [hlim.eventually (eventually_gt_atTop (2 * p))] with n hn
  intro x hx
  apply trimmedPrefix_short_relation_degrees a b hab (M n) n (hM n) _ _ hx
  simpa [alternatingWord_length] using hn

theorem card_maximalNonfree_trimmed_le (a b : ι) (M n p : ℕ) :
    (maximalNonfreeTuples p (trimmedPrefixFamily a b M n)).card ≤
      (nonfreePrefixTuples a b M (n + 1) p).card * p^(2*p) := by
  rw [trimmedPrefixFamily_eq]
  simpa only [nonfreeLabelTuples_prefix] using
    card_maximalNonfree_subfamily_le p (prefixLabelFamily a b M (n + 1))
      (Subtype.val : NonidentityPrefixIndex n → Fin (n+1) × Bool) Subtype.val_injective

open Filter in
theorem normalized_maximalNonfree_trimmed_tendsto_zero (a b : ι) (hab : a ≠ b)
    (M : ℕ → ℕ) (hM : ∀ n, 1 < M n) (p : ℕ) :
    Tendsto (fun n : ℕ => ((maximalNonfreeTuples p (trimmedPrefixFamily a b (M n) n)).card : ℝ) /
      (Fintype.card (NonidentityPrefixIndex n) : ℝ)^p) atTop (nhds 0) := by
  cases p with
  | zero => simp [maximalNonfreeTuples_zero]
  | succ p =>
    have hbase := (normalized_nonfreePrefix_card_tendsto_zero a b hab
      (fun m => M (m - 1)) (fun m => hM (m - 1)) p).comp (tendsto_add_atTop_nat 1)
    simp only [Function.comp_def, Nat.add_sub_cancel] at hbase
    have hlim := hbase.mul_const ((p + 1 : ℝ)^(2*(p+1)))
    simp only [zero_mul] at hlim
    apply squeeze_zero (fun n => by positivity) _ hlim
    intro n
    have hc : ((maximalNonfreeTuples (p+1) (trimmedPrefixFamily a b (M n) n)).card : ℝ) ≤
        ((nonfreePrefixTuples a b (M n) (n+1) (p+1)).card : ℝ) *
          (p+1 : ℝ)^(2*(p+1)) := by exact_mod_cast card_maximalNonfree_trimmed_le a b (M n) n (p+1)
    calc
      _ ≤ ((maximalNonfreeTuples (p+1) (trimmedPrefixFamily a b (M n) n)).card : ℝ) /
          ((n+1 : ℕ) : ℝ)^(p+1) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        apply pow_le_pow_left₀ (by positivity)
        rw [card_nonidentityPrefixIndex]
        exact_mod_cast (show n+1 ≤ 2*n+1 by omega)
      _ ≤ (((nonfreePrefixTuples a b (M n) (n+1) (p+1)).card : ℝ) *
          (p+1 : ℝ)^(2*(p+1))) / ((n+1 : ℕ) : ℝ)^(p+1) :=
        div_le_div_of_nonneg_right hc (by positivity)
      _ = _ := by ring

open Filter in
theorem card_nonidentityPrefixIndex_tendsto_atTop :
    Tendsto (fun n => Fintype.card (NonidentityPrefixIndex n)) atTop atTop := by
  simp_rw [card_nonidentityPrefixIndex]
  exact tendsto_atTop_mono (fun n => by omega : ∀ n : ℕ, n ≤ 2*n+1) tendsto_id

end CStarAbsorption
