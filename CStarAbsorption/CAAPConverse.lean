import CStarAbsorption.NormIsomorphismApproximation
import CStarAbsorption.CAAPTransition

/-! Nearby isomorphisms imply the local CAAP conditions. -/
namespace CStarAbsorption
variable {B : Type*} [CStarAlgebra B]

theorem relativeNormCAAP_of_nearbyIsomorphisms (τ : B → ℂ)
    (A Q : StarSubalgebra ℂ B) (hQA : Q ≤ A)
    (h : RelativeNormIsomorphismApprox τ A Q) : RelativeNormCAAP τ A Q :=
  fun F hF hFA z η ε hη hε =>
    match h F hF hFA (η / 2) (half_pos hη) with
    | ⟨φ, hφt, hφf, hφm⟩ =>
      match h (insert ((φ.symm z : A) : B) F) (hF.insert _)
          (Set.insert_subset_iff.mpr ⟨(φ.symm z).property, hFA⟩)
          (min (η / 2) ε) (lt_min (half_pos hη) hε) with
      | ⟨ψ, hψt, hψf, hψm⟩ =>
        ⟨ψ.symm.trans φ,
          caapTransition_trace φ ψ (fun a : A => (a : B)) τ hφt hψt,
          fun x hx => caapTransition_fixed φ ψ (fun a : A => (a : B))
            ⟨x, hQA hx⟩ (hφf _ hx) (hψf _ hx),
          fun x hx => (caapTransition_displacement φ ψ (fun a : A => (a : B))
            ⟨x, hFA hx⟩
            ((hψm _ (Set.mem_insert_of_mem _ hx)).trans_le (min_le_left _ _))
            (hφm _ hx)).trans_eq (add_halves η),
          ⟨(φ.symm z : B), (φ.symm z).property,
            (caapTransition_target_norm φ ψ (fun a : A => (a : B)) z).trans_lt
              ((hψm _ (Set.mem_insert _ _)).trans_le (min_le_right _ _))⟩⟩

theorem relativeNormCAAPWithImplementation_of_nearbyIsomorphisms (τ : B → ℂ)
    (A Q E : StarSubalgebra ℂ B) (hQA : Q ≤ A) (hEA : E ≤ A)
    (h : RelativeNormIsomorphismApproxWithImplementation τ A Q E) :
    RelativeNormCAAPWithImplementation τ A Q E :=
  fun F hF hFA z η ε κ hη hε hκ =>
    match h F hF hFA (η / 2) (κ / 2) (half_pos hη) (half_pos hκ) with
    | ⟨φ, U, hφt, hφf, hφm, hUl, hUr, hUs, hφi⟩ =>
      match h (insert ((φ.symm z : A) : B) F) (hF.insert _)
          (Set.insert_subset_iff.mpr ⟨(φ.symm z).property, hFA⟩)
          (min (η / 2) ε) (κ / 2) (lt_min (half_pos hη) hε) (half_pos hκ) with
      | ⟨ψ, V, hψt, hψf, hψm, hVl, hVr, hVs, hψi⟩ =>
        let α := ψ.symm.trans φ
        let hV := Unitary.mem_iff.mpr ⟨hVl, hVr⟩
        let hW := Unitary.mem_iff.mp
          (transition_implementer_unitary α hV (Unitary.mem_iff.mpr ⟨hUl, hUr⟩))
        ⟨α, star (α V) * U,
          caapTransition_trace φ ψ (fun a : A => (a : B)) τ hφt hψt,
          fun x hx => caapTransition_fixed φ ψ (fun a : A => (a : B))
            ⟨x, hQA hx⟩ (hφf _ hx) (hψf _ hx),
          fun x hx => (caapTransition_displacement φ ψ (fun a : A => (a : B))
            ⟨x, hFA hx⟩
            ((hψm _ (Set.mem_insert_of_mem _ hx)).trans_le (min_le_left _ _))
            (hφm _ hx)).trans_eq (add_halves η),
          ⟨(φ.symm z : B), (φ.symm z).property,
            (caapTransition_target_norm φ ψ (fun a : A => (a : B)) z).trans_lt
              ((hψm _ (Set.mem_insert _ _)).trans_le (min_le_right _ _))⟩,
          hW.1, hW.2,
          ((transition_implementer_norm α hV).trans_lt
            (add_lt_add hUs hVs)).trans_eq (add_halves κ),
          fun x hx => transition_implements φ ψ (fun a : A => (a : B)) V U hVl
            ⟨x, hEA hx⟩ (hψi _ hx) (hφi _ hx)⟩

theorem relativeNormCAAP_iff_nearbyIsomorphisms [TopologicalSpace.SeparableSpace B]
    (τ : B → ℂ) (hτ : Continuous τ) (A Q : StarSubalgebra ℂ B)
    [IsClosed (A : Set B)] (hQA : Q ≤ A) :
    RelativeNormCAAP τ A Q ↔ RelativeNormIsomorphismApprox τ A Q :=
  ⟨relativeNormCAAP_nearbyIsomorphisms τ hτ A Q,
    relativeNormCAAP_of_nearbyIsomorphisms τ A Q hQA⟩

theorem relativeNormCAAPWithImplementation_iff_nearbyIsomorphisms
    [TopologicalSpace.SeparableSpace B]
    (τ : B → ℂ) (hτ : Continuous τ) (A Q E : StarSubalgebra ℂ B)
    [IsClosed (A : Set B)] (hQA : Q ≤ A) (hEA : E ≤ A) :
    RelativeNormCAAPWithImplementation τ A Q E ↔
      RelativeNormIsomorphismApproxWithImplementation τ A Q E :=
  ⟨relativeNormCAAPWithImplementation_nearbyIsomorphisms τ hτ A Q E,
    relativeNormCAAPWithImplementation_of_nearbyIsomorphisms τ A Q E hQA hEA⟩

end CStarAbsorption
