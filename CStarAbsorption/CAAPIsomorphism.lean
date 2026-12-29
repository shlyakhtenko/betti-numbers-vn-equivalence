import CStarAbsorption.ApproximationSequenceLimits
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Nearby isomorphisms constructed from relative norm-CAAP -/
namespace CStarAbsorption
open Filter
open scoped Topology
variable {B : Type*} [CStarAlgebra B]

/-- The construction with explicit dense sequences and summable error budgets. -/
theorem relativeNormCAAPWithImplementation_isomorphism_of_budgets
    (τ : B → ℂ) (hτ : Continuous τ) (A Q E : StarSubalgebra ℂ B)
    [IsClosed (A : Set B)] (h : RelativeNormCAAPWithImplementation τ A Q E)
    (F : Set B) (hF : F.Finite) (hFA : F ⊆ A)
    (a : ℕ → A) (ha : DenseRange a) (z : ℕ → B) (hz : DenseRange z)
    (d k : ℕ → ℝ) (hd : Summable d) (hk : Summable k)
    (hdpos : ∀ n, 0 < d n) (hkpos : ∀ n, 0 < k n) :
    ∃ Φ : A ≃⋆ₐ[ℂ] B, ∃ U : B,
      (∀ x : A, τ (Φ x) = τ x) ∧
      (∀ x : A, (x : B) ∈ Q → Φ x = (x : B)) ∧
      (∀ x : A, (x : B) ∈ F → ‖Φ x - (x : B)‖ ≤ ∑' n, d n) ∧
      star U * U = 1 ∧ U * star U = 1 ∧ ‖U - 1‖ ≤ ∑' n, k n ∧
      (∀ x : A, (x : B) ∈ E → Φ x = U * (x : B) * star U) := by
  obtain ⟨s, hs0, hs⟩ := approximationSequence_exists τ A Q E h F hF hFA
    (fun n => a n) (fun n => z (Nat.unpair n).1) (fun n => (a n).property)
    d k hdpos hkpos
  obtain ⟨φ, U, hφ, hU⟩ := approximationSequence_limits τ A Q E s a ha
    (fun n => z (Nat.unpair n).1) d k hd hk hs
  have hiso : Isometry φ := pointwiseLimit_isometry atTop
    (fun n (x : A) => (s n).map x)
    (fun n => (StarAlgEquiv.isometry (s n).map).comp isometry_subtype_coe) φ hφ
  have hsurj := approximationSequence_limit_surjective τ A Q E s (fun n => a n)
    z hz d k hd hs φ hφ
  let ψ : A →⋆ₐ[ℂ] B := starAlgHomOfPointwiseLimit atTop
    (fun n => ((s n).map : B →⋆ₐ[ℂ] B).comp A.subtype) φ hφ
  let Φ : A ≃⋆ₐ[ℂ] B := StarAlgEquiv.ofBijective ψ ⟨hiso.injective, hsurj⟩
  obtain ⟨hUl, hUr, hUb⟩ := approximationSequence_unitary_limit τ A Q E s
    (fun n => a n) (fun n => z (Nat.unpair n).1) d k hk hs U hU
  refine ⟨Φ, U, ?_, ?_, ?_, hUl, hUr, ?_, ?_⟩
  · exact pointwiseLimit_trace atTop (fun n (x : A) => (s n).map x) φ hφ
      (fun x => τ x) τ hτ (fun n x => (s n).trace x)
  · intro x hx
    change φ x = (x : B)
    exact tendsto_nhds_unique (hφ x) (by
      have hc : (fun n => (s n).map (x : B)) = fun _ => (x : B) :=
        funext (fun n => (s n).fixed hx)
      rw [hc]
      exact tendsto_const_nhds)
  · intro x hx
    have hb := approximationSequence_control_tail τ A Q E s (fun n => a n)
      (fun n => z (Nat.unpair n).1) d k hd hs φ hφ 0 x
      (by simpa only [hs0, initialApproximationStage] using hx)
    simpa only [hs0, initialApproximationStage, Nat.zero_add] using hb
  · simpa only [hs0, initialApproximationStage] using hUb
  · intro x hx
    change φ x = U * (x : B) * star U
    exact tendsto_nhds_unique (hφ x) (by
      have hi : (fun n => (s n).map (x : B)) =
          fun n => (s n).unitary * (x : B) * star (s n).unitary :=
        funext (fun n => (s n).implemented hx)
      rw [hi]
      exact (hU.mul tendsto_const_nhds).mul hU.star)

/-- Relative norm-CAAP yields arbitrarily close surjective isomorphisms,
with an arbitrarily small implementing unitary on E. -/
theorem relativeNormCAAPWithImplementation_nearby_isomorphism
    [TopologicalSpace.SeparableSpace B]
    (τ : B → ℂ) (hτ : Continuous τ) (A Q E : StarSubalgebra ℂ B)
    [IsClosed (A : Set B)] (h : RelativeNormCAAPWithImplementation τ A Q E)
    (F : Set B) (hF : F.Finite) (hFA : F ⊆ A)
    (ε κ : ℝ) (hε : 0 < ε) (hκ : 0 < κ) :
    ∃ Φ : A ≃⋆ₐ[ℂ] B, ∃ U : B,
      (∀ x : A, τ (Φ x) = τ x) ∧
      (∀ x : A, (x : B) ∈ Q → Φ x = (x : B)) ∧
      (∀ x : A, (x : B) ∈ F → ‖Φ x - (x : B)‖ < ε) ∧
      star U * U = 1 ∧ U * star U = 1 ∧ ‖U - 1‖ < κ ∧
      (∀ x : A, (x : B) ∈ E → Φ x = U * (x : B) * star U) := by
  obtain ⟨a, ha⟩ := TopologicalSpace.exists_dense_seq A
  obtain ⟨z, hz⟩ := TopologicalSpace.exists_dense_seq B
  obtain ⟨Φ, U, ht, hf, hm, hl, hr, hU, hi⟩ :=
    relativeNormCAAPWithImplementation_isomorphism_of_budgets τ hτ A Q E h F hF hFA
      a ha z hz (fun n => (ε / 2) / 2 / 2 ^ n) (fun n => (κ / 2) / 2 / 2 ^ n)
      (summable_geometric_two' (ε / 2)) (summable_geometric_two' (κ / 2))
      (fun n => by positivity) (fun n => by positivity)
  refine ⟨Φ, U, ht, hf, ?_, hl, hr, ?_, hi⟩
  · intro x hx
    have hb := hm x hx
    rw [tsum_geometric_two'] at hb
    linarith
  · rw [tsum_geometric_two'] at hU
    linarith

/-- Every star automorphism fixes scalars, with implementing unitary 1. -/
theorem relativeNormCAAP_withImplementation_bot (τ : B → ℂ)
    (A Q : StarSubalgebra ℂ B) (h : RelativeNormCAAP τ A Q) :
    RelativeNormCAAPWithImplementation τ A Q ⊥ := by
  intro F hF hFA z η ε κ hη hε hκ
  obtain ⟨α, ht, hf, hm, hw⟩ := h F hF hFA z η ε hη hε
  refine ⟨α, 1, ht, hf, hm, hw, by simp, by simp, by simpa using hκ, ?_⟩
  intro x hx
  obtain ⟨c, rfl⟩ := StarSubalgebra.mem_bot.mp hx
  simp only [AlgHomClass.commutes, star_one, one_mul, mul_one]

/-- The ordinary relative norm-CAAP implication, without an implementation hypothesis. -/
theorem relativeNormCAAP_nearby_isomorphism [TopologicalSpace.SeparableSpace B]
    (τ : B → ℂ) (hτ : Continuous τ) (A Q : StarSubalgebra ℂ B)
    [IsClosed (A : Set B)] (h : RelativeNormCAAP τ A Q)
    (F : Set B) (hF : F.Finite) (hFA : F ⊆ A) (ε : ℝ) (hε : 0 < ε) :
    ∃ Φ : A ≃⋆ₐ[ℂ] B, (∀ x : A, τ (Φ x) = τ x) ∧
      (∀ x : A, (x : B) ∈ Q → Φ x = (x : B)) ∧
      (∀ x : A, (x : B) ∈ F → ‖Φ x - (x : B)‖ < ε) := by
  obtain ⟨Φ, _, ht, hf, hm, _⟩ := relativeNormCAAPWithImplementation_nearby_isomorphism
    τ hτ A Q ⊥ (relativeNormCAAP_withImplementation_bot τ A Q h)
    F hF hFA ε 1 hε zero_lt_one
  exact ⟨Φ, ht, hf, hm⟩

end CStarAbsorption
