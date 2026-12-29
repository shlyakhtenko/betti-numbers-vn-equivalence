import CStarAbsorption.VectorAAPTransition
import CStarAbsorption.VectorStateAutomorphismNormal

/-! Nearby trace-preserving isomorphisms imply the local vector AAP conditions. -/
namespace CStarAbsorption
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def RelativeVectorIsomorphismApprox (Ω : H)
    (M P Q : StarSubalgebra ℂ (H →L[ℂ] H)) (hPM : P ≤ M) : Prop :=
  ∀ F : Set M, F.Finite → (∀ a ∈ F, a.val ∈ P) →
    ∀ ε : ℝ, 0 < ε →
      ∃ φ : P ≃⋆ₐ[ℂ] M,
        (∀ a, inner ℂ Ω ((φ a).val Ω) = inner ℂ Ω (a.val Ω)) ∧
        (∀ a : P, a.val ∈ Q → φ a = StarSubalgebra.inclusion hPM a) ∧
        ∀ a : P, StarSubalgebra.inclusion hPM a ∈ F →
          ‖((φ a).val - a.val) Ω‖ < ε

def RelativeVectorIsomorphismApproxWithImplementation (Ω : H)
    (M P Q E : StarSubalgebra ℂ (H →L[ℂ] H)) (hPM : P ≤ M) : Prop :=
  ∀ F : Set M, F.Finite → (∀ a ∈ F, a.val ∈ P) →
    ∀ ε κ : ℝ, 0 < ε → 0 < κ →
      ∃ φ : P ≃⋆ₐ[ℂ] M, ∃ U : M,
        (∀ a, inner ℂ Ω ((φ a).val Ω) = inner ℂ Ω (a.val Ω)) ∧
        (∀ a : P, a.val ∈ Q → φ a = StarSubalgebra.inclusion hPM a) ∧
        (∀ a : P, StarSubalgebra.inclusion hPM a ∈ F →
          ‖((φ a).val - a.val) Ω‖ < ε) ∧
        star U * U = 1 ∧ U * star U = 1 ∧ ‖U - 1‖ < κ ∧
        ∀ a : P, a.val ∈ E →
          φ a = U * StarSubalgebra.inclusion hPM a * star U

set_option maxHeartbeats 800000 in
theorem relativeVectorAAPWithImplementation_of_nearbyIsomorphisms
    (M : VonNeumannAlgebra H) (Ω : H)
    (hcyc : DenseRange (cyclicEvaluation M.toStarSubalgebra.subtype.toAlgHom Ω))
    (P Q E : StarSubalgebra ℂ (H →L[ℂ] H)) (hPM : P ≤ M.toStarSubalgebra)
    (hQP : Q ≤ P) (hEP : E ≤ P)
    (h : RelativeVectorIsomorphismApproxWithImplementation Ω M.toStarSubalgebra P Q E hPM) :
    RelativeVectorAAPWithImplementation Ω M.toStarSubalgebra P Q E := by
  letI := vonNeumann_norm_isClosed M
  intro F hF hFP z η ε κ hη hε hκ
  let ι := StarSubalgebra.inclusion hPM
  obtain ⟨φ, U, hφt, hφf, hφm, hUl, hUr, hUs, hφi⟩ :=
    h F hF hFP (η / 2) (κ / 2) (half_pos hη) (half_pos hκ)
  obtain ⟨ψ, V, hψt, hψf, hψm, hVl, hVr, hVs, hψi⟩ :=
    h (insert (ι (φ.symm z)) F) (hF.insert _)
      (fun x hx => by
        rcases Set.mem_insert_iff.mp hx with rfl | hx
        · exact (φ.symm z).property
        · exact hFP x hx)
      (min (η / 2) ε) (κ / 2) (lt_min (half_pos hη) hε) (half_pos hκ)
  let α := ψ.symm.trans φ
  have ht := caapTransition_trace φ ψ ι (fun b => inner ℂ Ω (b.val Ω)) hφt hψt
  have hV := Unitary.mem_iff.mpr ⟨hVl, hVr⟩
  have hW := Unitary.mem_iff.mp
    (transition_implementer_unitary α hV (Unitary.mem_iff.mpr ⟨hUl, hUr⟩))
  refine ⟨α, star (α V) * U, vectorStateAutomorphism_wot_continuous M Ω hcyc α ht,
    ht, ?_, ?_, ?_, hW.1, hW.2, ?_, ?_⟩
  · intro x hx
    exact caapTransition_fixed φ ψ ι ⟨x.val, hQP hx⟩ (hφf _ hx) (hψf _ hx)
  · intro x hx
    exact (vectorTransition_displacement M Ω φ ψ ι hφt hψt ⟨x.val, hFP x hx⟩
      ((hψm _ (Set.mem_insert_of_mem _ hx)).trans_le (min_le_left _ _))
      (hφm _ hx)).trans_eq (add_halves η)
  · exact ⟨ι (φ.symm z), (φ.symm z).property,
      (vectorTransition_target_norm M Ω φ ψ ι hφt hψt z).trans_lt
        ((hψm _ (Set.mem_insert _ _)).trans_le (min_le_right _ _))⟩
  · exact ((transition_implementer_norm α hV).trans_lt
      (add_lt_add hUs hVs)).trans_eq (add_halves κ)
  · intro x hx
    exact transition_implements φ ψ ι V U hVl ⟨x.val, hEP hx⟩ (hψi _ hx) (hφi _ hx)

set_option maxHeartbeats 800000 in
theorem relativeVectorAAP_of_nearbyIsomorphisms
    (M : VonNeumannAlgebra H) (Ω : H)
    (hcyc : DenseRange (cyclicEvaluation M.toStarSubalgebra.subtype.toAlgHom Ω))
    (P Q : StarSubalgebra ℂ (H →L[ℂ] H)) (hPM : P ≤ M.toStarSubalgebra)
    (hQP : Q ≤ P)
    (h : RelativeVectorIsomorphismApprox Ω M.toStarSubalgebra P Q hPM) :
    RelativeVectorAAP Ω M.toStarSubalgebra P Q := by
  letI := vonNeumann_norm_isClosed M
  intro F hF hFP z η ε hη hε
  let ι := StarSubalgebra.inclusion hPM
  obtain ⟨φ, hφt, hφf, hφm⟩ := h F hF hFP (η / 2) (half_pos hη)
  obtain ⟨ψ, hψt, hψf, hψm⟩ :=
    h (insert (ι (φ.symm z)) F) (hF.insert _)
      (fun x hx => by
        rcases Set.mem_insert_iff.mp hx with rfl | hx
        · exact (φ.symm z).property
        · exact hFP x hx)
      (min (η / 2) ε) (lt_min (half_pos hη) hε)
  let α := ψ.symm.trans φ
  have ht := caapTransition_trace φ ψ ι (fun b => inner ℂ Ω (b.val Ω)) hφt hψt
  refine ⟨α, vectorStateAutomorphism_wot_continuous M Ω hcyc α ht, ht, ?_, ?_, ?_⟩
  · intro x hx
    exact caapTransition_fixed φ ψ ι ⟨x.val, hQP hx⟩ (hφf _ hx) (hψf _ hx)
  · intro x hx
    exact (vectorTransition_displacement M Ω φ ψ ι hφt hψt ⟨x.val, hFP x hx⟩
      ((hψm _ (Set.mem_insert_of_mem _ hx)).trans_le (min_le_left _ _))
      (hφm _ hx)).trans_eq (add_halves η)
  · exact ⟨ι (φ.symm z), (φ.symm z).property,
      (vectorTransition_target_norm M Ω φ ψ ι hφt hψt z).trans_lt
        ((hψm _ (Set.mem_insert _ _)).trans_le (min_le_right _ _))⟩

end CStarAbsorption
