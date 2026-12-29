import CStarAbsorption.MomentErrorBound

/-! # Bounding nonfree support words by nonfree label enumerations -/
namespace CStarAbsorption
variable {I G : Type*} [Fintype I] [DecidableEq I] [Group G]

noncomputable def nonfreeLabelTuples (p : ℕ) (z : I → G) : Finset (Fin p → I) := by
  classical
  exact Finset.univ.filter (fun labels => ¬ Function.Injective (FreeGroup.lift (z ∘ labels)))

omit [Fintype I] in
theorem nonfree_support_factor (p : ℕ) (z : I → G) (x : Fin (2 * p) → I)
    (hsize : (Finset.univ.image x).card = p) (hnonfree : ¬ TupleSupportFree z x) :
    ∃ labels : Fin p → I, ∃ pattern : Fin (2 * p) → Fin p,
      labels ∘ pattern = x ∧ ¬ Function.Injective (FreeGroup.lift (z ∘ labels)) := by
  classical
  let S := Finset.univ.image x
  have hcard : Fintype.card S = p := by simpa only [Fintype.card_coe] using hsize
  let e : S ≃ Fin p := Fintype.equivFinOfCardEq hcard
  let labels : Fin p → I := fun i => (e.symm i).val
  let pattern : Fin (2 * p) → Fin p := fun i => e ⟨x i, Finset.mem_image.mpr
    ⟨i, Finset.mem_univ i, rfl⟩⟩
  refine ⟨labels, pattern, ?_, ?_⟩
  · funext i
    simp [labels, pattern]
  · intro hf
    apply hnonfree
    exact lift_injective_of_reindex (fun i : S => z i.val) e.symm hf

theorem card_maximalNonfreeTuples_le (p : ℕ) (z : I → G) :
    (maximalNonfreeTuples p z).card ≤ (nonfreeLabelTuples p z).card * p ^ (2 * p) := by
  classical
  let D := (nonfreeLabelTuples p z) ×ˢ (Finset.univ : Finset (Fin (2 * p) → Fin p))
  have hs : maximalNonfreeTuples p z ⊆ D.image (fun a => a.1 ∘ a.2) := by
    intro x hx
    obtain ⟨hsize, hnf⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨labels, pattern, he, hn⟩ := nonfree_support_factor p z x hsize hnf
    apply Finset.mem_image.mpr
    refine ⟨(labels,pattern), ?_, he⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩,
      Finset.mem_univ _⟩
  calc
    _ ≤ (D.image (fun a => a.1 ∘ a.2)).card := Finset.card_le_card hs
    _ ≤ D.card := Finset.card_image_le
    _ = _ := by simp [D]

omit [DecidableEq I] in
theorem nonfreeLabelTuples_zero (z : I → G) : nonfreeLabelTuples 0 z = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro labels hl
  simp only [nonfreeLabelTuples, Finset.mem_filter, Finset.mem_univ, true_and] at hl
  exact hl (fun a b _ => Subsingleton.elim a b)

theorem maximalNonfreeTuples_zero (z : I → G) : maximalNonfreeTuples 0 z = ∅ := by
  have h := card_maximalNonfreeTuples_le 0 z
  rw [nonfreeLabelTuples_zero] at h
  simpa using h

def prefixLabelFamily {ι : Type*} (a b : ι) (M m : ℕ) (j : Fin m × Bool) : FreeGroup ι :=
  cond j.2 (specialHalfPrefix a b M j.1.val) (specialPrefix a b M j.1.val)

theorem nonfreeLabelTuples_prefix {ι : Type*} (a b : ι) (M m p : ℕ) :
    nonfreeLabelTuples p (prefixLabelFamily a b M m) = nonfreePrefixTuples a b M m p := rfl

theorem card_maximalNonfree_prefix_le {ι : Type*} (a b : ι) (hab : a ≠ b)
    (M m p : ℕ) (hM : 1 < M) :
    (maximalNonfreeTuples (p + 1) (prefixLabelFamily a b M m)).card ≤
      (((2 * (p + 1) + 2 * (p + 1) ^ 2) * m ^ p) * 2 ^ (p + 1)) *
        (p + 1) ^ (2 * (p + 1)) := by
  apply (card_maximalNonfreeTuples_le (p + 1) _).trans
  rw [nonfreeLabelTuples_prefix]
  exact Nat.mul_le_mul_right _ (card_nonfreePrefixTuples_le a b hab M m hM)

open Filter in
theorem normalized_maximalNonfree_prefix_tendsto_zero {ι : Type*}
    (a b : ι) (hab : a ≠ b) (M : ℕ → ℕ) (hM : ∀ m, 1 < M m) (p : ℕ) :
    Tendsto (fun m : ℕ =>
      ((maximalNonfreeTuples p (prefixLabelFamily a b (M m) m)).card : ℝ) / (m : ℝ)^p)
      atTop (nhds 0) := by
  cases p with
  | zero => simp [maximalNonfreeTuples_zero]
  | succ p =>
    have hlim := (normalized_nonfreePrefix_card_tendsto_zero a b hab M hM p).mul_const
      ((p + 1 : ℝ) ^ (2 * (p + 1)))
    simp only [zero_mul] at hlim
    apply squeeze_zero (fun m => by positivity) _ hlim
    intro m
    have hc : ((maximalNonfreeTuples (p + 1) (prefixLabelFamily a b (M m) m)).card : ℝ) ≤
        ((nonfreePrefixTuples a b (M m) m (p + 1)).card : ℝ) *
          (p + 1 : ℝ) ^ (2 * (p + 1)) := by
      have h := card_maximalNonfreeTuples_le (p + 1) (prefixLabelFamily a b (M m) m)
      rw [nonfreeLabelTuples_prefix] at h
      exact_mod_cast h
    have hd := div_le_div_of_nonneg_right hc (show (0 : ℝ) ≤ (m : ℝ)^(p + 1) by positivity)
    convert hd using 1; ring

omit [DecidableEq I] in
theorem card_nonfreeLabelTuples_subfamily_le {J : Type*} [Fintype J]
    (p : ℕ) (z : I → G) (f : J → I) (hf : Function.Injective f) :
    (nonfreeLabelTuples p (z ∘ f)).card ≤ (nonfreeLabelTuples p z).card := by
  classical
  have hi : Function.Injective (fun x : Fin p → J => f ∘ x) := by
    intro x y he
    funext j
    exact hf (congrFun he j)
  have hs : (nonfreeLabelTuples p (z ∘ f)).image (fun x => f ∘ x) ⊆ nonfreeLabelTuples p z := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    simpa only [nonfreeLabelTuples, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.comp_assoc] using hx
  calc
    _ = ((nonfreeLabelTuples p (z ∘ f)).image (fun x => f ∘ x)).card :=
      (Finset.card_image_of_injective _ hi).symm
    _ ≤ _ := Finset.card_le_card hs

omit [DecidableEq I] in
theorem card_maximalNonfree_subfamily_le {J : Type*} [Fintype J] [DecidableEq J]
    (p : ℕ) (z : I → G) (f : J → I) (hf : Function.Injective f) :
    (maximalNonfreeTuples p (z ∘ f)).card ≤ (nonfreeLabelTuples p z).card * p^(2*p) := by
  exact (card_maximalNonfreeTuples_le p (z ∘ f)).trans
    (Nat.mul_le_mul_right _ (card_nonfreeLabelTuples_subfamily_le p z f hf))

end CStarAbsorption
