import CStarAbsorption.CAAPIsomorphism
import Mathlib.Topology.MetricSpace.Equicontinuity

/-! # Pointwise approximating isomorphisms from norm-CAAP -/
namespace CStarAbsorption
open Filter
open scoped Topology

/-- For isometries, convergence on a dense subset extends to every point. -/
theorem isometries_tendsto_of_dense {I X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : I → X → Y) (hf : ∀ i, Isometry (f i)) (g : X → Y) (hg : Continuous g)
    (l : Filter I) (S : Set X) (hS : Dense S)
    (hconv : ∀ x ∈ S, Tendsto (fun i => f i x) l (𝓝 (g x))) :
    ∀ x, Tendsto (fun i => f i x) l (𝓝 (g x)) := by
  have he : Equicontinuous f := Metric.equicontinuous_of_continuity_modulus
    id tendsto_id _ (fun x y i => (hf i).dist_eq x y |>.le)
  exact fun x => (he.isClosed_setOf_tendsto hg).closure_subset_iff.mpr hconv (hS x)

variable {B : Type*} [CStarAlgebra B]

/-- The isomorphisms converge pointwise to inclusion and their implementers to 1. -/
theorem relativeNormCAAPWithImplementation_isomorphism_sequence
    [TopologicalSpace.SeparableSpace B]
    (τ : B → ℂ) (hτ : Continuous τ) (A Q E : StarSubalgebra ℂ B)
    [IsClosed (A : Set B)] (h : RelativeNormCAAPWithImplementation τ A Q E) :
    ∃ Φ : ℕ → A ≃⋆ₐ[ℂ] B, ∃ U : ℕ → B,
      (∀ n x, τ (Φ n x) = τ x) ∧
      (∀ n (x : A), (x : B) ∈ Q → Φ n x = (x : B)) ∧
      (∀ x : A, Tendsto (fun n => Φ n x) atTop (𝓝 (x : B))) ∧
      (∀ n, star (U n) * U n = 1 ∧ U n * star (U n) = 1) ∧
      Tendsto U atTop (𝓝 1) ∧
      (∀ n (x : A), (x : B) ∈ E → Φ n x = U n * (x : B) * star (U n)) := by
  obtain ⟨a, ha⟩ := TopologicalSpace.exists_dense_seq A
  let F : ℕ → Set B := fun n => (fun j => (a j : B)) '' Set.Iic n
  have hF (n : ℕ) : (F n).Finite := (Set.finite_Iic n).image _
  have hFA (n : ℕ) : F n ⊆ A := by
    rintro _ ⟨j, _, rfl⟩
    exact (a j).property
  choose Φ U ht hf hm hl hr hU hi using fun n =>
    relativeNormCAAPWithImplementation_nearby_isomorphism τ hτ A Q E h
      (F n) (hF n) (hFA n) (1 / ((n : ℝ) + 1)) (1 / ((n : ℝ) + 1))
      (by positivity) (by positivity)
  refine ⟨Φ, U, ht, hf, ?_, fun n => ⟨hl n, hr n⟩, ?_, hi⟩
  · apply isometries_tendsto_of_dense (fun n x => Φ n x)
      (fun n => StarAlgEquiv.isometry (Φ n)) (fun x : A => (x : B))
      continuous_subtype_val atTop (Set.range a) ha
    rintro _ ⟨j, rfl⟩
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall (fun n => norm_nonneg _)) ?_
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact eventually_atTop.mpr ⟨j, fun n hn => (hm n (a j) ⟨j, hn, rfl⟩).le⟩
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun n => norm_nonneg _) (fun n => (hU n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat

theorem relativeNormCAAP_isomorphism_sequence [TopologicalSpace.SeparableSpace B]
    (τ : B → ℂ) (hτ : Continuous τ) (A Q : StarSubalgebra ℂ B)
    [IsClosed (A : Set B)] (h : RelativeNormCAAP τ A Q) :
    ∃ Φ : ℕ → A ≃⋆ₐ[ℂ] B,
      (∀ n x, τ (Φ n x) = τ x) ∧
      (∀ n (x : A), (x : B) ∈ Q → Φ n x = (x : B)) ∧
      (∀ x : A, Tendsto (fun n => Φ n x) atTop (𝓝 (x : B))) := by
  obtain ⟨Φ, _, ht, hf, hc, _⟩ :=
    relativeNormCAAPWithImplementation_isomorphism_sequence τ hτ A Q ⊥
      (relativeNormCAAP_withImplementation_bot τ A Q h)
  exact ⟨Φ, ht, hf, hc⟩

/-- The sequence yields a point-norm limit endomorphism whose range is exactly A. -/
theorem relativeNormCAAP_limit_endomorphism [TopologicalSpace.SeparableSpace B]
    (τ : B → ℂ) (hτ : Continuous τ) (A Q : StarSubalgebra ℂ B)
    [IsClosed (A : Set B)] (hQA : Q ≤ A) (h : RelativeNormCAAP τ A Q) :
    ∃ ρ : B →⋆ₐ[ℂ] B, ∃ α : ℕ → B ≃⋆ₐ[ℂ] B,
      Set.range ρ = (A : Set B) ∧ (∀ b, τ (ρ b) = τ b) ∧
      (∀ n b, τ (α n b) = τ b) ∧ (∀ n, Set.EqOn (α n) id Q) ∧
      (∀ b, Tendsto (fun n => α n b) atTop (𝓝 (ρ b))) := by
  obtain ⟨Φ, ht, hf, hc⟩ := relativeNormCAAP_isomorphism_sequence τ hτ A Q h
  let ρ : B →⋆ₐ[ℂ] B := A.subtype.comp ((Φ 0).symm : B →⋆ₐ[ℂ] A)
  let α : ℕ → B ≃⋆ₐ[ℂ] B := fun n => (Φ 0).symm.trans (Φ n)
  refine ⟨ρ, α, ?_, ?_, ?_, ?_, ?_⟩
  · ext b
    constructor
    · rintro ⟨c, rfl⟩
      exact ((Φ 0).symm c).property
    · intro hb
      exact ⟨Φ 0 ⟨b, hb⟩, by change ((Φ 0).symm (Φ 0 ⟨b, hb⟩) : B) = b; simp⟩
  · intro b
    simpa only [StarAlgEquiv.apply_symm_apply] using (ht 0 ((Φ 0).symm b)).symm
  · intro n b
    change τ (Φ n ((Φ 0).symm b)) = τ b
    rw [ht n]
    simpa only [StarAlgEquiv.apply_symm_apply] using (ht 0 ((Φ 0).symm b)).symm
  · intro n b hb
    have he : (Φ 0).symm b = (⟨b, hQA hb⟩ : A) := by
      apply (Φ 0).injective
      change Φ 0 ((Φ 0).symm b) = Φ 0 ⟨b, hQA hb⟩
      rw [StarAlgEquiv.apply_symm_apply, hf 0 _ hb]
    change Φ n ((Φ 0).symm b) = b
    rw [he, hf n _ hb]
  · intro b
    exact hc ((Φ 0).symm b)

end CStarAbsorption
