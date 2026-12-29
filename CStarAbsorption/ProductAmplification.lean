import CStarAbsorption.GroupInclusion

/-! Bounded star-algebra amplification over arbitrary tail coordinates. -/

namespace CStarAbsorption
open Complementation
noncomputable def productHilbertSlice {G K : Type*} (ξ : GroupHilbert (G × K)) (t : K) :
    GroupHilbert G :=
  ⟨fun g => ξ (g, t), memℓp_gen (by
    simpa using
    (hilbert_sq_summable ξ).prod_symm.prod_factor t)⟩

theorem productHilbertSlice_apply {G K : Type*} (ξ : GroupHilbert (G × K)) (t : K) (g : G) :
    productHilbertSlice ξ t g = ξ (g, t) := rfl

theorem productHilbertSlice_norm_sq_summable {G K : Type*} (ξ : GroupHilbert (G × K)) :
    Summable (fun t => ‖productHilbertSlice ξ t‖ ^ (2 : ℕ)) := by
  simpa only [hilbert_norm_sq, productHilbertSlice_apply] using
    (hilbert_sq_summable ξ).prod_symm.prod

theorem norm_sq_eq_product_slice_sum {G K : Type*} (ξ : GroupHilbert (G × K)) :
    ‖ξ‖ ^ (2 : ℕ) = ∑' t, ‖productHilbertSlice ξ t‖ ^ (2 : ℕ) := by
  simp only [hilbert_norm_sq, productHilbertSlice_apply]
  exact ((Equiv.prodComm K G).tsum_eq (fun w => ‖ξ w‖ ^ (2 : ℕ))).symm.trans
    (hilbert_sq_summable ξ).prod_symm.tsum_prod

theorem productAmplification_slice_bound {G K : Type*}
    (T : GroupHilbert G →L[ℂ] GroupHilbert G) (ξ : GroupHilbert (G × K)) (t : K) :
    ‖T (productHilbertSlice ξ t)‖ ^ (2 : ℕ) ≤ ‖T‖ ^ 2 * ‖productHilbertSlice ξ t‖ ^ 2 := by
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2

theorem productAmplification_slice_summable {G K : Type*}
    (T : GroupHilbert G →L[ℂ] GroupHilbert G) (ξ : GroupHilbert (G × K)) :
    Summable (fun t => ‖T (productHilbertSlice ξ t)‖ ^ (2 : ℕ)) := by
  exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (productAmplification_slice_bound T ξ) ((productHilbertSlice_norm_sq_summable ξ).mul_left _)

theorem productAmplification_coordinate_summable {G K : Type*}
    (T : GroupHilbert G →L[ℂ] GroupHilbert G) (ξ : GroupHilbert (G × K)) :
    Summable (fun w : G × K => ‖T (productHilbertSlice ξ w.2) w.1‖ ^ (2 : ℕ)) := by
  exact ((summable_prod_of_nonneg
    (f := fun w : K × G => ‖T (productHilbertSlice ξ w.1) w.2‖ ^ (2 : ℕ))
    (fun _ => sq_nonneg _)).2
    ⟨fun t => hilbert_sq_summable (T (productHilbertSlice ξ t)), by
      simpa only [← hilbert_norm_sq] using productAmplification_slice_summable T ξ⟩).prod_symm

noncomputable def productAmplificationVector {G K : Type*}
    (T : GroupHilbert G →L[ℂ] GroupHilbert G) (ξ : GroupHilbert (G × K)) : GroupHilbert (G × K) :=
  ⟨fun w => T (productHilbertSlice ξ w.2) w.1, memℓp_gen (by
    simpa using productAmplification_coordinate_summable T ξ)⟩

theorem productHilbertSlice_productAmplificationVector {G K : Type*}
    (T : GroupHilbert G →L[ℂ] GroupHilbert G) (ξ : GroupHilbert (G × K)) (t : K) :
    productHilbertSlice (productAmplificationVector T ξ) t = T (productHilbertSlice ξ t) := by
  rfl

theorem productAmplificationVector_norm_le {G K : Type*}
    (T : GroupHilbert G →L[ℂ] GroupHilbert G) (ξ : GroupHilbert (G × K)) :
    ‖productAmplificationVector T ξ‖ ≤ ‖T‖ * ‖ξ‖ := by
  have hs : ‖productAmplificationVector T ξ‖ ^ 2 ≤ (‖T‖ * ‖ξ‖) ^ 2 := by
    calc
      ‖productAmplificationVector T ξ‖ ^ 2 = ∑' t, ‖T (productHilbertSlice ξ t)‖ ^ 2 := by
        simp only [norm_sq_eq_product_slice_sum, productHilbertSlice_productAmplificationVector]
      _ ≤ ∑' t, ‖T‖ ^ 2 * ‖productHilbertSlice ξ t‖ ^ 2 :=
        Summable.tsum_le_tsum (productAmplification_slice_bound T ξ)
          (productAmplification_slice_summable T ξ)
          ((productHilbertSlice_norm_sq_summable ξ).mul_left _)
      _ = ‖T‖ ^ 2 * ‖ξ‖ ^ 2 := by rw [tsum_mul_left, ← norm_sq_eq_product_slice_sum]
      _ = (‖T‖ * ‖ξ‖) ^ 2 := (mul_pow _ _ _).symm
  nlinarith [norm_nonneg (productAmplificationVector T ξ),
    mul_nonneg (norm_nonneg T) (norm_nonneg ξ)]

theorem productHilbertSlice_add {G K : Type*} (ξ η : GroupHilbert (G × K)) (t : K) :
    productHilbertSlice (ξ + η) t = productHilbertSlice ξ t + productHilbertSlice η t := rfl

theorem productHilbertSlice_smul {G K : Type*} (c : ℂ) (ξ : GroupHilbert (G × K)) (t : K) :
    productHilbertSlice (c • ξ) t = c • productHilbertSlice ξ t := rfl

noncomputable def productAmplificationLinearMap {G K : Type*}
    (T : GroupHilbert G →L[ℂ] GroupHilbert G) :
    GroupHilbert (G × K) →ₗ[ℂ] GroupHilbert (G × K) where
  toFun := productAmplificationVector T
  map_add' ξ η := lp.ext (by
    funext w
    simp only [productAmplificationVector, productHilbertSlice_add, map_add,
      lp.coeFn_add, Pi.add_apply])
  map_smul' c ξ := lp.ext (by
    funext w
    simp only [productAmplificationVector, productHilbertSlice_smul, map_smul,
      lp.coeFn_smul, Pi.smul_apply,
      RingHom.id_apply])

noncomputable def productAmplification {G K : Type*}
    (T : GroupHilbert G →L[ℂ] GroupHilbert G) : GroupHilbert (G × K) →L[ℂ] GroupHilbert (G × K) :=
  (productAmplificationLinearMap T).mkContinuous ‖T‖ (productAmplificationVector_norm_le T)

theorem productAmplification_apply {G K : Type*}
    (T : GroupHilbert G →L[ℂ] GroupHilbert G) (ξ : GroupHilbert (G × K)) (w : G × K) :
    productAmplification T ξ w = T (productHilbertSlice ξ w.2) w.1 := rfl

theorem productAmplification_norm_le {G K : Type*}
    (T : GroupHilbert G →L[ℂ] GroupHilbert G) :
    ‖productAmplification (K := K) T‖ ≤ ‖T‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (productAmplificationVector_norm_le T)

theorem productHilbertSlice_productAmplification {G K : Type*}
    (T : GroupHilbert G →L[ℂ] GroupHilbert G) (ξ : GroupHilbert (G × K)) (t : K) :
    productHilbertSlice (productAmplification (K := K) T ξ) t = T (productHilbertSlice ξ t) := rfl

theorem productAmplification_mul {G K : Type*}
    (T R : GroupHilbert G →L[ℂ] GroupHilbert G) :
    productAmplification (K := K) (T * R) =
      productAmplification (K := K) T * productAmplification (K := K) R := by
  ext ξ w
  simp only [ContinuousLinearMap.mul_apply, productAmplification_apply,
    productHilbertSlice_productAmplification]

theorem inner_eq_product_slice_sum {G K : Type*} (ξ η : GroupHilbert (G × K)) :
    inner ℂ ξ η = ∑' t, inner ℂ (productHilbertSlice ξ t) (productHilbertSlice η t) := by
  simp only [lp.inner_eq_tsum, productHilbertSlice_apply]
  exact ((Equiv.prodComm K G).tsum_eq
    (fun w => inner ℂ (ξ w) (η w))).symm.trans (lp.summable_inner ξ η).prod_symm.tsum_prod

theorem productAmplification_star {G K : Type*}
    (T : GroupHilbert G →L[ℂ] GroupHilbert G) :
    productAmplification (K := K) (star T) = star (productAmplification (K := K) T) := by
  rw [ContinuousLinearMap.star_eq_adjoint (productAmplification (K := K) T),
    ContinuousLinearMap.eq_adjoint_iff]
  intro ξ η
  simp only [inner_eq_product_slice_sum, productHilbertSlice_productAmplification,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

theorem productAmplification_one (G K : Type*) :
    productAmplification (K := K) (1 : GroupHilbert G →L[ℂ] GroupHilbert G) = 1 := by
  ext ξ w
  rfl

theorem productAmplification_add {G K : Type*}
    (T R : GroupHilbert G →L[ℂ] GroupHilbert G) :
    productAmplification (K := K) (T + R) =
      productAmplification (K := K) T + productAmplification (K := K) R := by
  ext ξ w
  rfl

noncomputable def productAmplificationHom (G K : Type*) :
    (GroupHilbert G →L[ℂ] GroupHilbert G) →⋆ₐ[ℂ]
      (GroupHilbert (G × K) →L[ℂ] GroupHilbert (G × K)) where
  toFun := productAmplification
  map_zero' := by ext ξ w; rfl
  map_one' := productAmplification_one G K
  map_add' := productAmplification_add
  map_mul' := productAmplification_mul
  commutes' c := by ext ξ w; rfl
  map_star' := productAmplification_star

theorem productHilbertSlice_delta_same {G K : Type*} (g : G) (k : K) :
    productHilbertSlice (groupDelta (g, k)) k = groupDelta g := by
  classical
  apply lp.ext
  exact funext (fun h => by simp [productHilbertSlice_apply, groupDelta_eq_single,
    lp.single_apply, Pi.single_apply])

theorem productAmplification_delta_state {G K : Type*}
    (T : GroupHilbert G →L[ℂ] GroupHilbert G) (g : G) (k : K) :
    inner ℂ (groupDelta (g, k)) (productAmplification T (groupDelta (g, k))) =
      inner ℂ (groupDelta g) (T (groupDelta g)) := by
  rw [groupDelta_inner, productAmplification_apply, productHilbertSlice_delta_same,
    groupDelta_inner]
end CStarAbsorption
