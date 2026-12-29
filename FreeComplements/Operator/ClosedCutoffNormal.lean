import FreeComplements.Operator.ClosedCutoffConvergence

/-! # F02: full one-sided normal-functional convergence -/

namespace FreeComplements
open CStarAbsorption Filter
open scoped Topology ComplexOrder

theorem monotone_complex_right_limit (f : ℝ → ℂ) (hm : Monotone f)
    (hf : Tendsto (fun j : ℕ => f (1 / ((j : ℝ) + 1))) atTop (𝓝 (f 0))) :
    Tendsto f (𝓝[Set.Ici 0] 0) (𝓝 (f 0)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨j, hj⟩ := (Metric.tendsto_nhds.mp hf ε hε).exists
  have hjpos : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hjpos)] with t ht htj
  have hn := CStarAlgebra.norm_le_norm_of_nonneg_of_le (sub_nonneg.mpr (hm ht))
    (sub_le_sub_right (hm htj.le) (f 0))
  rw [dist_eq_norm] at hj ⊢
  exact hn.trans_lt hj

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem closedCutoffLimit_normal_functional_tendsto (V : VonNeumannAlgebra H)
    (τ : V.toStarSubalgebra →ₗ[ℂ] ℂ) (hpos : ∀ a, 0 ≤ a → 0 ≤ τ a)
    (hnormal : ∀ (U : ℕ → V.toStarSubalgebra) (S : V.toStarSubalgebra),
      (∀ j, 0 ≤ U j) → Monotone U → IsLUB (Set.range U) S →
        Tendsto (fun j => τ (U j)) atTop (𝓝 (τ S)))
    (X : H →L[ℂ] H) (hX : 0 ≤ X) (hmem : X ∈ V) :
    Tendsto (fun t => τ ⟨closedCutoffLimit X t, closedCutoffLimit_mem V X hmem t⟩)
      (𝓝[Set.Ici 0] 0) (𝓝 (τ ⟨closedCutoffLimit X 0, closedCutoffLimit_mem V X hmem 0⟩)) := by
  have hτ : Monotone τ := by
    intro a b hab
    have hp : 0 ≤ b - a := show (0 : H →L[ℂ] H) ≤ b.val - a.val from sub_nonneg.mpr hab
    have hv := hpos (b - a) hp
    rw [map_sub] at hv
    exact sub_nonneg.mp hv
  apply monotone_complex_right_limit
  · intro s t hst
    exact hτ (closedCutoffLimit_threshold_mono X hst)
  · apply closedCutoffLimit_antitone_normal_functional V τ hnormal X hX hmem
    · intro j
      positivity
    · intro i j hij
      exact one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hij 1)
    · exact tendsto_one_div_add_atTop_nhds_zero_nat

theorem closedCutoffLimit_normal_functional_tendsto_zero (V : VonNeumannAlgebra H)
    (τ : V.toStarSubalgebra →ₗ[ℂ] ℂ) (hpos : ∀ a, 0 ≤ a → 0 ≤ τ a)
    (hnormal : ∀ (U : ℕ → V.toStarSubalgebra) (S : V.toStarSubalgebra),
      (∀ j, 0 ≤ U j) → Monotone U → IsLUB (Set.range U) S →
        Tendsto (fun j => τ (U j)) atTop (𝓝 (τ S)))
    (X : H →L[ℂ] H) (hX : 0 ≤ X) (hmem : X ∈ V) (hi : Function.Injective X) :
    Tendsto (fun t => τ ⟨closedCutoffLimit X t, closedCutoffLimit_mem V X hmem t⟩)
      (𝓝[Set.Ici 0] 0) (𝓝 0) := by
  have heq : (⟨closedCutoffLimit X 0, closedCutoffLimit_mem V X hmem 0⟩ : V.toStarSubalgebra) = 0 :=
    Subtype.ext (closedCutoffLimit_zero_of_injective X hX hi)
  simpa only [heq, map_zero] using
    closedCutoffLimit_normal_functional_tendsto V τ hpos hnormal X hX hmem

end FreeComplements
