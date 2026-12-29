import CStarAbsorption.CAAPConverse

/-! Finite composition in Proposition 1.11, with the actual nested inclusions. -/
namespace CStarAbsorption
variable {B : Type*} [CStarAlgebra B]

/-- Identify an ambient subalgebra with its pullback to a containing subalgebra. -/
def nestedStarSubalgebraEquiv (L N : StarSubalgebra ℂ B) (hLN : L ≤ N) :
    L ≃⋆ₐ[ℂ] L.comap N.subtype where
  toFun a := ⟨⟨a, hLN a.property⟩, a.property⟩
  invFun a := ⟨a.val.val, a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_star' _ := rfl
  map_smul' _ _ := rfl

theorem composition_implementer_norm {u v : B} (hv : v ∈ unitary B) :
    ‖u * v - 1‖ ≤ ‖u - 1‖ + ‖v - 1‖ := by
  calc
    ‖u * v - 1‖ ≤ ‖u * v - v‖ + ‖v - 1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖(u - 1) * v‖ + ‖v - 1‖ := by rw [sub_mul, one_mul]
    _ = ‖u - 1‖ + ‖v - 1‖ := congrArg (· + ‖v - 1‖)
      (CStarRing.norm_mul_mem_unitary _ hv)

theorem composition_implements {N : Type*} [CStarAlgebra N]
    (ψ : N ≃⋆ₐ[ℂ] B) (U y a : N) (V z : B)
    (ha : a = U * y * star U) (hy : ψ y = V * z * star V) :
    ψ a = (ψ U * V) * z * star (ψ U * V) := by
  simpa only [map_mul, map_star, hy, star_mul, mul_assoc] using congrArg ψ ha

theorem composition_map_norm {N : Type*} [CStarAlgebra N]
    (ψ : N ≃⋆ₐ[ℂ] B) (U : N) : ‖ψ U - 1‖ = ‖U - 1‖ := by
  simpa only [map_sub, map_one] using StarAlgEquiv.norm_map ψ (U - 1)

/-- The nearby-isomorphism characterization composes along the original inclusions. -/
theorem relativeNormIsomorphismApproxWithImplementation_trans
    (τ : B → ℂ) (L N Q E : StarSubalgebra ℂ B) [IsClosed (N : Set B)]
    (hLN : L ≤ N)
    (hL : RelativeNormIsomorphismApproxWithImplementation (fun x : N => τ x)
      (L.comap N.subtype) (Q.comap N.subtype) (E.comap N.subtype))
    (hN : RelativeNormIsomorphismApproxWithImplementation τ N Q E) :
    RelativeNormIsomorphismApproxWithImplementation τ L Q E :=
  fun F hF hFL ε κ hε hκ =>
    let e := nestedStarSubalgebraEquiv L N hLN
    match hL (N.subtype ⁻¹' F) (hF.preimage Subtype.val_injective.injOn)
      (fun _ hx => hFL hx) (ε / 2) (κ / 2) (half_pos hε) (half_pos hκ) with
    | ⟨φ, U, hφt, hφf, hφm, hUl, hUr, hUs, hφi⟩ =>
      match hN ((fun x : L => φ (e x)) '' (L.subtype ⁻¹' F))
        ((hF.preimage Subtype.val_injective.injOn).image _)
        (fun _ ⟨a, _, ha⟩ => ha ▸ (φ (e a)).property) (ε / 2) (κ / 2) (half_pos hε) (half_pos hκ) with
      | ⟨ψ, V, hψt, hψf, hψm, hVl, hVr, hVs, hψi⟩ =>
        let hW := Unitary.mem_iff.mp ((unitary B).mul_mem
          (Unitary.map_mem ψ (Unitary.mem_iff.mpr ⟨hUl, hUr⟩))
          (Unitary.mem_iff.mpr ⟨hVl, hVr⟩))
        ⟨(e.trans φ).trans ψ, ψ U * V,
          fun x => (hψt _).trans (hφt (e x)),
          fun x hx => (congrArg ψ (hφf (e x) hx)).trans (hψf _ hx),
          fun x hx =>
            ((norm_sub_le_norm_sub_add_norm_sub (ψ (φ (e x))) (φ (e x) : B) x).trans_lt
              (add_lt_add (hψm _ ⟨x, hx, rfl⟩) (hφm (e x) hx))).trans_eq
                (add_halves ε),
          hW.1, hW.2,
          ((composition_implementer_norm (Unitary.mem_iff.mpr ⟨hVl, hVr⟩)).trans_lt
            (add_lt_add ((composition_map_norm ψ U).trans_lt hUs) hVs)).trans_eq
              (add_halves κ),
          fun x hx => composition_implements ψ U (e x).val (φ (e x)) V x
            (hφi (e x) hx) (hψi _ hx)⟩

/-- Ordinary nearby isomorphisms compose without an implementation assumption. -/
theorem relativeNormIsomorphismApprox_trans
    (τ : B → ℂ) (L N Q : StarSubalgebra ℂ B) [IsClosed (N : Set B)]
    (hLN : L ≤ N)
    (hL : RelativeNormIsomorphismApprox (fun x : N => τ x)
      (L.comap N.subtype) (Q.comap N.subtype))
    (hN : RelativeNormIsomorphismApprox τ N Q) :
    RelativeNormIsomorphismApprox τ L Q :=
  fun F hF hFL ε hε =>
    let e := nestedStarSubalgebraEquiv L N hLN
    match hL (N.subtype ⁻¹' F) (hF.preimage Subtype.val_injective.injOn)
      (fun _ hx => hFL hx) (ε / 2) (half_pos hε) with
    | ⟨φ, hφt, hφf, hφm⟩ =>
      match hN ((fun x : L => φ (e x)) '' (L.subtype ⁻¹' F))
        ((hF.preimage Subtype.val_injective.injOn).image _)
        (fun _ ⟨a, _, ha⟩ => ha ▸ (φ (e a)).property) (ε / 2) (half_pos hε) with
      | ⟨ψ, hψt, hψf, hψm⟩ =>
        ⟨(e.trans φ).trans ψ,
          fun x => (hψt _).trans (hφt (e x)),
          fun x hx => (congrArg ψ (hφf (e x) hx)).trans (hψf _ hx),
          fun x hx =>
            ((norm_sub_le_norm_sub_add_norm_sub (ψ (φ (e x))) (φ (e x) : B) x).trans_lt
              (add_lt_add (hψm _ ⟨x, hx, rfl⟩) (hφm (e x) hx))).trans_eq
                (add_halves ε)⟩

/-- Proposition 1.11(1), C*-case, including norm-small implementation. -/
theorem relativeNormCAAPWithImplementation_trans [TopologicalSpace.SeparableSpace B]
    (τ : B → ℂ) (hτ : Continuous τ) (L N Q E : StarSubalgebra ℂ B)
    [IsClosed (L : Set B)] [IsClosed (N : Set B)]
    (hLN : L ≤ N) (hQL : Q ≤ L) (hEL : E ≤ L)
    (hL : RelativeNormCAAPWithImplementation (fun x : N => τ x)
      (L.comap N.subtype) (Q.comap N.subtype) (E.comap N.subtype))
    (hN : RelativeNormCAAPWithImplementation τ N Q E) :
    RelativeNormCAAPWithImplementation τ L Q E :=
  let hclosed : IsClosed ((L.comap N.subtype : StarSubalgebra ℂ N) : Set N) :=
    (show IsClosed (L : Set B) from inferInstance).preimage continuous_subtype_val
  relativeNormCAAPWithImplementation_of_nearbyIsomorphisms τ L Q E hQL hEL
    (relativeNormIsomorphismApproxWithImplementation_trans τ L N Q E hLN
      (@relativeNormCAAPWithImplementation_nearbyIsomorphisms N _ _ (fun x : N => τ x)
        (hτ.comp continuous_subtype_val) (L.comap N.subtype) (Q.comap N.subtype)
        (E.comap N.subtype) hclosed hL)
      (relativeNormCAAPWithImplementation_nearbyIsomorphisms τ hτ N Q E hN))

/-- Proposition 1.11(1), ordinary C*-case. -/
theorem relativeNormCAAP_trans [TopologicalSpace.SeparableSpace B]
    (τ : B → ℂ) (hτ : Continuous τ) (L N Q : StarSubalgebra ℂ B)
    [IsClosed (L : Set B)] [IsClosed (N : Set B)]
    (hLN : L ≤ N) (hQL : Q ≤ L)
    (hL : RelativeNormCAAP (fun x : N => τ x)
      (L.comap N.subtype) (Q.comap N.subtype))
    (hN : RelativeNormCAAP τ N Q) : RelativeNormCAAP τ L Q :=
  let hclosed : IsClosed ((L.comap N.subtype : StarSubalgebra ℂ N) : Set N) :=
    (show IsClosed (L : Set B) from inferInstance).preimage continuous_subtype_val
  relativeNormCAAP_of_nearbyIsomorphisms τ L Q hQL
    (relativeNormIsomorphismApprox_trans τ L N Q hLN
      (@relativeNormCAAP_nearbyIsomorphisms N _ _ (fun x : N => τ x)
        (hτ.comp continuous_subtype_val) (L.comap N.subtype) (Q.comap N.subtype) hclosed hL)
      (relativeNormCAAP_nearbyIsomorphisms τ hτ N Q hN))

end CStarAbsorption
