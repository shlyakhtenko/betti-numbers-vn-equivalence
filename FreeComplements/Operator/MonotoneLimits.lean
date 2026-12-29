import CStarAbsorption.VonNeumannMonotoneLimits

/-! # F01: bounded monotone strong limits and normal-functional convergence -/

namespace FreeComplements
open CStarAbsorption Filter
open scoped Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem positive_monotone_sequence_limit (T : ℕ → H →L[ℂ] H) (C : ℝ)
    (hp : ∀ j, 0 ≤ T j) (hm : Monotone T) (hb : ∀ j, T j ≤ C • 1) :
    ∃ S : H →L[ℂ] H, 0 ≤ S ∧ S ≤ C • 1 ∧ IsLUB (Set.range T) S ∧
      ∀ x, Tendsto (fun j => T j x) atTop (𝓝 (S x)) := by
  obtain ⟨S, hS, ht⟩ := monotone_operator_exists_strong_lub T hm ‖C • (1 : H →L[ℂ] H)‖
    (norm_nonneg _) (fun j => CStarAlgebra.norm_le_norm_of_nonneg_of_le (hp j) (hb j))
  refine ⟨S, (hp 0).trans (hS.1 (Set.mem_range_self 0)), ?_, hS, ht⟩
  apply hS.2
  rintro _ ⟨j, rfl⟩
  exact hb j

theorem positive_antitone_sequence_limit (T : ℕ → H →L[ℂ] H) (C : ℝ)
    (hp : ∀ j, 0 ≤ T j) (hm : Antitone T) (hb : ∀ j, T j ≤ C • 1) :
    ∃ S : H →L[ℂ] H, 0 ≤ S ∧ S ≤ C • 1 ∧
      ∀ x, Tendsto (fun j => T j x) atTop (𝓝 (S x)) := by
  obtain ⟨S, ht⟩ := monotone_operator_exists_strong_limit (fun j => -T j)
    (fun _ _ hij => neg_le_neg (hm hij)) ‖C • (1 : H →L[ℂ] H)‖ (norm_nonneg _)
    (fun j => by simpa only [norm_neg] using
      CStarAlgebra.norm_le_norm_of_nonneg_of_le (hp j) (hb j))
  have hlim : ∀ x, Tendsto (fun j => T j x) atTop (𝓝 ((-S) x)) := by
    intro x
    simpa only [ContinuousLinearMap.neg_apply, neg_neg] using (ht x).neg
  exact ⟨-S, strong_limit_nonneg T (-S) atTop (Eventually.of_forall hp) hlim,
    strong_limit_le T (-S) (C • 1) atTop (Eventually.of_forall hb) hlim, hlim⟩

theorem vonNeumann_positive_monotone_sequence_limit (V : VonNeumannAlgebra H)
    (T : ℕ → H →L[ℂ] H) (C : ℝ) (hmem : ∀ j, T j ∈ V)
    (hp : ∀ j, 0 ≤ T j) (hm : Monotone T) (hb : ∀ j, T j ≤ C • 1) :
    ∃ S : H →L[ℂ] H, S ∈ V ∧ 0 ≤ S ∧ S ≤ C • 1 ∧ IsLUB (Set.range T) S ∧
      ∀ x, Tendsto (fun j => T j x) atTop (𝓝 (S x)) := by
  obtain ⟨S, hpS, hbS, hsup, ht⟩ := positive_monotone_sequence_limit T C hp hm hb
  exact ⟨S, vonNeumann_strong_limit_mem V T S atTop hmem ht, hpS, hbS, hsup, ht⟩

theorem vonNeumann_positive_antitone_sequence_limit (V : VonNeumannAlgebra H)
    (T : ℕ → H →L[ℂ] H) (C : ℝ) (hmem : ∀ j, T j ∈ V)
    (hp : ∀ j, 0 ≤ T j) (hm : Antitone T) (hb : ∀ j, T j ≤ C • 1) :
    ∃ S : H →L[ℂ] H, S ∈ V ∧ 0 ≤ S ∧ S ≤ C • 1 ∧
      ∀ x, Tendsto (fun j => T j x) atTop (𝓝 (S x)) := by
  obtain ⟨S, hpS, hbS, ht⟩ := positive_antitone_sequence_limit T C hp hm hb
  exact ⟨S, vonNeumann_strong_limit_mem V T S atTop hmem ht, hpS, hbS, ht⟩

omit [CompleteSpace H] in
theorem strong_sequence_vector_functional (T : ℕ → H →L[ℂ] H) (S : H →L[ℂ] H)
    (ht : ∀ x, Tendsto (fun j => T j x) atTop (𝓝 (S x))) (Ω : H) :
    Tendsto (fun j => inner ℂ Ω (T j Ω)) atTop (𝓝 (inner ℂ Ω (S Ω))) :=
  tendsto_const_nhds.inner (𝕜 := ℂ) (ht Ω)

theorem vonNeumann_monotone_normal_functional_limit (V : VonNeumannAlgebra H)
    (τ : V.toStarSubalgebra → ℂ)
    (hnormal : ∀ (U : ℕ → V.toStarSubalgebra) (S : V.toStarSubalgebra),
      (∀ j, 0 ≤ U j) → Monotone U → IsLUB (Set.range U) S →
        Tendsto (fun j => τ (U j)) atTop (𝓝 (τ S)))
    (T : ℕ → V.toStarSubalgebra) (C : ℝ) (hp : ∀ j, 0 ≤ T j)
    (hm : Monotone T) (hb : ∀ j, (T j).val ≤ C • 1) :
    ∃ S : V.toStarSubalgebra, 0 ≤ S ∧ S.val ≤ C • 1 ∧ IsLUB (Set.range T) S ∧
      (∀ x, Tendsto (fun j => (T j).val x) atTop (𝓝 (S.val x))) ∧
      Tendsto (fun j => τ (T j)) atTop (𝓝 (τ S)) := by
  obtain ⟨S, hmem, hpS, hbS, hsup, ht⟩ :=
    vonNeumann_positive_monotone_sequence_limit V (fun j => (T j).val) C
      (fun j => (T j).property) hp hm hb
  let s : V.toStarSubalgebra := ⟨S, hmem⟩
  have hs : IsLUB (Set.range T) s := by
    constructor
    · rintro _ ⟨j, rfl⟩
      exact hsup.1 (Set.mem_range_self j)
    · intro x hx
      apply hsup.2
      rintro _ ⟨j, rfl⟩
      exact hx (Set.mem_range_self j)
  exact ⟨s, hpS, hbS, hs, ht, hnormal T s hp hm hs⟩

theorem vonNeumann_antitone_normal_functional_limit (V : VonNeumannAlgebra H)
    (τ : V.toStarSubalgebra →ₗ[ℂ] ℂ)
    (hnormal : ∀ (U : ℕ → V.toStarSubalgebra) (S : V.toStarSubalgebra),
      (∀ j, 0 ≤ U j) → Monotone U → IsLUB (Set.range U) S →
        Tendsto (fun j => τ (U j)) atTop (𝓝 (τ S)))
    (T : ℕ → V.toStarSubalgebra) (C : ℝ) (hp : ∀ j, 0 ≤ T j)
    (hm : Antitone T) (hb : ∀ j, (T j).val ≤ C • 1) :
    ∃ S : V.toStarSubalgebra, 0 ≤ S ∧ S.val ≤ C • 1 ∧
      (∀ x, Tendsto (fun j => (T j).val x) atTop (𝓝 (S.val x))) ∧
      Tendsto (fun j => τ (T j)) atTop (𝓝 (τ S)) := by
  have hpos (j : ℕ) : 0 ≤ T 0 - T j := by
    change (0 : H →L[ℂ] H) ≤ (T 0).val - (T j).val
    exact sub_nonneg.mpr (hm (Nat.zero_le j))
  have hmono : Monotone (fun j => T 0 - T j) := by
    intro i j hij
    change (T 0).val - (T i).val ≤ (T 0).val - (T j).val
    have hij' : (T j).val ≤ (T i).val := hm hij
    exact sub_le_sub_left hij' _
  have hbound (j : ℕ) : (T 0 - T j).val ≤ C • 1 :=
    (show (T 0).val - (T j).val ≤ (T 0).val from sub_le_self _ (hp j)).trans (hb 0)
  obtain ⟨S, _, _, _, ht, hτ⟩ := vonNeumann_monotone_normal_functional_limit V τ hnormal
    (fun j => T 0 - T j) C hpos hmono hbound
  have hlim : ∀ x, Tendsto (fun j => (T j).val x) atTop (𝓝 ((T 0 - S).val x)) := by
    intro x
    have ht' : Tendsto (fun j => (T 0).val x - (T j).val x) atTop (𝓝 (S.val x)) := ht x
    change Tendsto (fun j => (T j).val x) atTop (𝓝 ((T 0).val x - S.val x))
    simpa only [sub_sub_cancel] using
      (tendsto_const_nhds (x := (T 0).val x)).sub ht'
  refine ⟨T 0 - S, ?_, ?_, hlim, ?_⟩
  · exact strong_limit_nonneg _ _ atTop (Eventually.of_forall hp) hlim
  · exact strong_limit_le _ _ _ atTop (Eventually.of_forall hb) hlim
  · simpa only [map_sub, sub_sub_cancel] using
      (tendsto_const_nhds (x := τ (T 0))).sub hτ

end FreeComplements
