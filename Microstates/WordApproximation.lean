import Microstates.ThreeSteps
import CStarAbsorption.TracialIsomorphismApprox
/-! The last step of Lemma 5.10, with the old generators and the three
chosen words as a single finite family of tests. -/
namespace Microstates.WordApproximation
open CStarAbsorption Filter
open scoped Topology ComplexOrder
noncomputable section

variable {A I : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [Finite I] (τ : FaithfulTracialState A) (N B : StarSubalgebra ℂ A)

local notation "J" => traceHilbertInclusion (faithfulTraceOfState τ)

theorem compose (h : RelativeTracialIsomorphismApprox τ N B)
    (θ : A ≃⋆ₐ[ℂ] A) (ht : ∀ a, τ.positiveMap (θ a) = τ.positiveMap a)
    (hb : Set.EqOn θ id B) (x : I → N) (y : I → A)
    {ε : ℝ} (he : 0 < ε) (hm : ∀ i, ‖J (θ (x i) - y i)‖ ≤ 3 * (ε/4)) :
    ∃ φ : N ≃⋆ₐ[ℂ] A, (∀ a, τ.positiveMap (φ a) = τ.positiveMap a.val) ∧
      (∀ a : N, a.val ∈ B → φ a = a.val) ∧
      ∀ i, ‖J (φ (x i) - y i)‖ < ε := by
  obtain ⟨ψ,hψ,hfix,hmove⟩ := h (Set.range (fun i => (x i : A)))
    (Set.finite_range _) (by rintro _ ⟨i,rfl⟩; exact (x i).property)
    (ε/4) (by positivity)
  refine ⟨ψ.trans θ,fun a => (ht _).trans (hψ a),?_,?_⟩
  · intro a ha
    change θ (ψ a) = _
    rw [hfix a ha]
    exact hb ha
  intro i
  have e : ‖J (θ (ψ (x i)) - θ (x i))‖ < ε/4 := by
    rw [← map_sub]
    exact (traceHilbertInclusion_norm_of_traceHom τ τ (θ : A →⋆ₐ[ℂ] A) ht _).trans_lt
      (hmove (x i) ⟨i,rfl⟩)
  change ‖J (θ (ψ (x i)) - y i)‖ < ε
  rw [← sub_add_sub_cancel (θ (ψ (x i))) (θ (x i)) (y i),map_add]
  exact (norm_add_le _ _).trans_lt ((add_lt_add_of_lt_of_le e (hm i)).trans_eq (by ring))


open ThreeSteps

theorem simultaneous (h : RelativeTracialIsomorphismApprox τ N B)
    (θ : Fin 3 → A ≃⋆ₐ[ℂ] A)
    (ht : ∀ i a, τ.positiveMap (θ i a) = τ.positiveMap a)
    (hb : ∀ i, Set.EqOn (θ i) id B)
    (x w : Fin 3 → N) (y : Fin 3 → A) {ε : ℝ} (he : 0 < ε)
    (hx : ∀ i j, gap τ (θ i (x j)) (x j) ≤ ε/4)
    (hw : ∀ i j, j < i → gap τ (θ i (w j)) (w j) ≤ ε/4)
    (hy : ∀ i, gap τ (θ i (w i)) (y i) ≤ ε/4)
    (hf : ∀ i j, i < j → θ i (y j) = y j) :
    ∃ φ : N ≃⋆ₐ[ℂ] A, (∀ a, τ.positiveMap (φ a) = τ.positiveMap a.val) ∧
      (∀ a : N, a.val ∈ B → φ a = a.val) ∧
      (∀ j, gap τ (φ (x j)) (x j) < ε) ∧ (∀ j, gap τ (φ (w j)) (y j) < ε) := by
  obtain ⟨u,hu,hfix,hg,hw'⟩ := telescope τ θ ht B hb (fun j => x j) (fun j => w j) y hx hw hy hf
  have hm (i : Fin 3 ⊕ Fin 3) :
      gap τ (u (Sum.elim x w i : N)) (Sum.elim (fun j => (x j : A)) y i) ≤ 3 * (ε/4) := by
    cases i with
    | inl j => exact hg j
    | inr j =>
      exact (hw' j).trans (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity))
  obtain ⟨φ,hφ,hb',hh⟩ := compose τ N B h u hu hfix (Sum.elim x w)
    (Sum.elim (fun j => (x j : A)) y) he hm
  exact ⟨φ,hφ,hb',fun j => hh (.inl j),fun j => hh (.inr j)⟩

end
end Microstates.WordApproximation
