import CStarAbsorption.CAAPComposition

/-! Actual nearby isomorphisms and implementer estimates for increasing CAAP chains. -/
namespace CStarAbsorption
variable {B : Type*} [CStarAlgebra B]

/-- Apply CAAP at a nested inclusion and retain the original ambient coordinates. -/
theorem nestedCAAP_nearby [TopologicalSpace.SeparableSpace B]
    (τ : B → ℂ) (hτ : Continuous τ) (L N Q E : StarSubalgebra ℂ B)
    [IsClosed (L : Set B)] [IsClosed (N : Set B)] (hLN : L ≤ N)
    (h : RelativeNormCAAPWithImplementation (fun x : N => τ x)
      (L.comap N.subtype) (Q.comap N.subtype) (E.comap N.subtype))
    (F : Set L) (hF : F.Finite) (ε κ : ℝ) (hε : 0 < ε) (hκ : 0 < κ) :
    ∃ ψ : L ≃⋆ₐ[ℂ] N, ∃ V : N,
      (∀ x, τ (ψ x) = τ x) ∧
      (∀ x : L, (x : B) ∈ Q → (ψ x : B) = x) ∧
      (∀ x ∈ F, ‖(ψ x : B) - x‖ < ε) ∧
      star V * V = 1 ∧ V * star V = 1 ∧ ‖V - 1‖ < κ ∧
      (∀ x : L, (x : B) ∈ E → (ψ x : B) = (V : B) * x * star (V : B)) :=
  let e := nestedStarSubalgebraEquiv L N hLN
  let hc : IsClosed ((L.comap N.subtype : StarSubalgebra ℂ N) : Set N) :=
    (show IsClosed (L : Set B) from inferInstance).preimage continuous_subtype_val
  match (@relativeNormCAAPWithImplementation_nearbyIsomorphisms N _ _
    (fun x : N => τ x) (hτ.comp continuous_subtype_val)
    (L.comap N.subtype) (Q.comap N.subtype) (E.comap N.subtype) hc h)
      ((fun x : L => (e x).val) '' F) (hF.image _)
      (fun _ ⟨x, _, hx⟩ => hx ▸ (e x).property) ε κ hε hκ with
  | ⟨ψ, V, ht, hf, hm, hl, hr, hb, hi⟩ =>
    ⟨e.trans ψ, V, fun x => ht (e x),
      fun x hx => congrArg Subtype.val (hf (e x) hx),
      fun x hx => hm (e x) ⟨x, hx, rfl⟩, hl, hr, hb,
      fun x hx => congrArg Subtype.val (hi (e x) hx)⟩

/-- The old implementer must itself be among the moved elements. -/
theorem increasingImplementer_increment {u v w : B} (hu : u ∈ unitary B) :
    ‖u * v - w‖ ≤ ‖v - 1‖ + ‖u - w‖ := by
  calc
    ‖u * v - w‖ ≤ ‖u * v - u‖ + ‖u - w‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖u * (v - 1)‖ + ‖u - w‖ := by rw [mul_sub, mul_one]
    _ = ‖v - 1‖ + ‖u - w‖ := congrArg (· + ‖u - w‖)
      (CStarRing.norm_mem_unitary_mul _ hu)

/-- Extend a current isomorphism using only the next consecutive CAAP inclusion. -/
theorem increasingCAAP_successor [TopologicalSpace.SeparableSpace B]
    (τ : B → ℂ) (hτ : Continuous τ) (A L N Q E : StarSubalgebra ℂ B)
    [IsClosed (L : Set B)] [IsClosed (N : Set B)]
    (hAL : A ≤ L) (hLN : L ≤ N)
    (h : RelativeNormCAAPWithImplementation (fun x : N => τ x)
      (L.comap N.subtype) (Q.comap N.subtype) (E.comap N.subtype))
    (φ : A ≃⋆ₐ[ℂ] L) (U : L) (hU : U ∈ unitary L)
    (hφt : ∀ x, τ (φ x) = τ x)
    (hφf : ∀ x : A, (x : B) ∈ Q → (φ x : B) = x)
    (hφi : ∀ x : A, (x : B) ∈ E → (φ x : B) = (U : B) * x * star (U : B))
    (F : Set A) (hF : F.Finite) (ε κ : ℝ) (hε : 0 < ε) (hκ : 0 < κ) :
    ∃ χ : A ≃⋆ₐ[ℂ] N, ∃ W : N,
      (∀ x, τ (χ x) = τ x) ∧
      (∀ x : A, (x : B) ∈ Q → (χ x : B) = x) ∧
      (∀ x ∈ F, ‖(χ x : B) - (φ x : B)‖ < ε) ∧
      W ∈ unitary N ∧
      ‖(W : B) - (U : B)‖ < ε + κ ∧ ‖W - 1‖ < ‖U - 1‖ + κ ∧
      (∀ x : A, (x : B) ∈ E → (χ x : B) = (W : B) * x * star (W : B)) :=
  match nestedCAAP_nearby τ hτ L N Q E hLN h (insert U (φ '' F))
      ((hF.image φ).insert U) ε κ hε hκ with
  | ⟨ψ, V, ht, hf, hm, hl, hr, hb, hi⟩ =>
    let hψU := Unitary.map_mem ψ hU
    let hV := Unitary.mem_iff.mpr ⟨hl, hr⟩
    ⟨φ.trans ψ, ψ U * V,
      fun x => (ht (φ x)).trans (hφt x),
      fun x hx => (hf (φ x) ((hφf x hx).symm ▸ hx)).trans (hφf x hx),
      fun x hx => hm (φ x) (Set.mem_insert_of_mem U ⟨x, hx, rfl⟩),
      (unitary N).mul_mem hψU hV,
      ((increasingImplementer_increment (w := ⟨U, hLN U.property⟩) hψU).trans_lt
        (add_lt_add hb (hm U (Set.mem_insert U _)))).trans_eq (add_comm κ ε),
      (composition_implementer_norm hV).trans_lt
        ((add_lt_add_of_le_of_lt (le_refl ‖ψ U - 1‖) hb).trans_eq
          (congrArg (· + κ) (composition_map_norm ψ U))),
      fun x hx => congrArg Subtype.val
        (composition_implements ψ U ⟨x, hAL x.property⟩ (φ x) V
          ⟨x, hLN (hAL x.property)⟩ (Subtype.ext (hφi x hx))
          (Subtype.ext (hi ⟨x, hAL x.property⟩ hx)))⟩

end CStarAbsorption
