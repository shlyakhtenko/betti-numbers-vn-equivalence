import FreeComplements.Operator.CoordinateProjection
import CStarAbsorption.GroupInclusion

/-! # Finite-coset Parseval and Bessel estimates for right-equivariant operators -/

namespace FreeComplements
open Complementation CStarAbsorption
variable {G : Type*} [Group G]

theorem right_equivariant_coefficient (v : GroupHilbert G →L[ℂ] GroupHilbert G)
    (k r s : G) (hv : v.comp (rightRegularOperator k) = (rightRegularOperator k).comp v) :
    v (groupDelta (r * k⁻¹)) s = v (groupDelta r) (s * k) := by
  have h := congrArg (fun T : GroupHilbert G →L[ℂ] GroupHilbert G => T (groupDelta r) s) hv
  simpa only [ContinuousLinearMap.comp_apply, rightRegularOperator,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    rightRegular_delta, rightRegular_apply] using h

omit [Group G] in
theorem operator_coefficient_adjoint_norm (v : GroupHilbert G →L[ℂ] GroupHilbert G)
    (r s : G) : ‖v (groupDelta r) s‖ = ‖v.adjoint (groupDelta s) r‖ := by
  rw [← groupDelta_inner, ← groupDelta_inner, v.adjoint_inner_right]
  exact norm_inner_symm _ _

theorem right_equivariant_adjoint_coefficient_norm
    (v : GroupHilbert G →L[ℂ] GroupHilbert G) (k r s : G)
    (hv : v.comp (rightRegularOperator k) = (rightRegularOperator k).comp v) :
    ‖v (groupDelta r) (s * k)‖ = ‖v.adjoint (groupDelta s) (r * k⁻¹)‖ :=
  (congrArg norm (right_equivariant_coefficient v k r s hv)).symm.trans
    (operator_coefficient_adjoint_norm v (r * k⁻¹) s)

omit [Group G] in
theorem hilbert_coefficients_sq_tsum_le {I : Type*} (ξ : GroupHilbert G)
    (f : I → G) (hf : Function.Injective f) :
    (∑' i, ‖ξ (f i)‖ ^ (2 : ℕ)) ≤ ‖ξ‖ ^ (2 : ℕ) := by
  rw [hilbert_norm_sq]
  exact Summable.tsum_le_tsum_of_inj f hf (fun _ _ => sq_nonneg _)
    (fun _ => le_rfl) ((hilbert_sq_summable ξ).comp_injective hf) (hilbert_sq_summable ξ)

omit [Group G] in
theorem hilbert_norm_sq_reindex_support {I : Type*} (ξ : GroupHilbert G)
    (f : I → G) (hf : Function.Injective f) (hs : Function.support ξ ⊆ Set.range f) :
    ‖ξ‖ ^ (2 : ℕ) = ∑' i, ‖ξ (f i)‖ ^ (2 : ℕ) := by
  rw [hilbert_norm_sq]
  apply (hf.tsum_eq ?_).symm
  intro g hg
  apply hs
  intro hz
  exact hg (by simp [hz])

omit [Group G] in
theorem contraction_adjoint_delta_sum_le_card {I : Type*} [Fintype I]
    (v : GroupHilbert G →L[ℂ] GroupHilbert G) (hv : ‖v‖ ≤ 1) (s : I → G) :
    ∑ i, ‖v.adjoint (groupDelta (s i))‖ ^ (2 : ℕ) ≤ Fintype.card I := by
  calc
    _ ≤ ∑ _ : I, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      have hb : ‖v.adjoint (groupDelta (s i))‖ ≤ 1 := by
        simpa only [groupDelta_norm, mul_one, ContinuousLinearMap.adjoint.norm_map] using
          (v.adjoint.le_opNorm (groupDelta (s i))).trans
            (mul_le_mul_of_nonneg_right (by simpa using hv) (norm_nonneg _))
      nlinarith [norm_nonneg (v.adjoint (groupDelta (s i)))]
    _ = _ := by simp

theorem coset_inverse_coordinates_injective (K : Subgroup G) {I : Type*} (a : I → G)
    (ha : Function.Injective (fun p : I × K => a p.1 * (p.2 : G))) :
    Function.Injective (fun p : I × K => a p.1 * (p.2 : G)⁻¹) :=
  ha.comp (Equiv.prodCongr (Equiv.refl I) (Equiv.inv K)).injective

theorem coset_supported_norm_sq (K : Subgroup G) {J : Type*} [Fintype J]
    (s : J → G) (hs : Function.Injective (fun p : J × K => s p.1 * (p.2 : G)))
    (ξ : GroupHilbert G)
    (hξ : Function.support ξ ⊆ Set.range (fun p : J × K => s p.1 * (p.2 : G))) :
    ‖ξ‖ ^ (2 : ℕ) = ∑ j, ∑' k : K, ‖ξ (s j * (k : G))‖ ^ (2 : ℕ) := by
  rw [hilbert_norm_sq_reindex_support ξ _ hs hξ]
  simpa only [Function.comp_def, tsum_fintype] using
    ((hilbert_sq_summable ξ).comp_injective hs).tsum_prod

theorem coset_coefficients_sq_sum_le (K : Subgroup G) {I : Type*} [Fintype I]
    (a : I → G) (ha : Function.Injective (fun p : I × K => a p.1 * (p.2 : G)))
    (ξ : GroupHilbert G) :
    (∑ i, ∑' k : K, ‖ξ (a i * (k : G)⁻¹)‖ ^ (2 : ℕ)) ≤ ‖ξ‖ ^ (2 : ℕ) := by
  have hi := coset_inverse_coordinates_injective K a ha
  have ht := hilbert_coefficients_sq_tsum_le ξ _ hi
  have he : (∑' p : I × K, ‖ξ (a p.1 * (p.2 : G)⁻¹)‖ ^ (2 : ℕ)) =
      ∑ i, ∑' k : K, ‖ξ (a i * (k : G)⁻¹)‖ ^ (2 : ℕ) := by
    simpa only [Function.comp_def, tsum_fintype] using
      ((hilbert_sq_summable ξ).comp_injective hi).tsum_prod
  rw [← he]
  exact ht

theorem finite_coset_bessel (K : Subgroup G) {I J : Type*} [Fintype I] [Fintype J]
    (a : I → G) (s : J → G)
    (ha : Function.Injective (fun p : I × K => a p.1 * (p.2 : G)))
    (hs : Function.Injective (fun p : J × K => s p.1 * (p.2 : G)))
    (v : GroupHilbert G →L[ℂ] GroupHilbert G)
    (hv : ∀ k : K, v.comp (rightRegularOperator (k : G)) =
      (rightRegularOperator (k : G)).comp v)
    (hrange : ∀ ξ, Function.support (v ξ) ⊆
      Set.range (fun p : J × K => s p.1 * (p.2 : G))) :
    (∑ i, ‖v (groupDelta (a i))‖ ^ (2 : ℕ)) ≤
      ∑ j, ‖v.adjoint (groupDelta (s j))‖ ^ (2 : ℕ) := by
  calc
    _ = ∑ i, ∑ j, ∑' k : K, ‖v (groupDelta (a i)) (s j * (k : G))‖ ^ (2 : ℕ) := by
      exact Finset.sum_congr rfl (fun i _ =>
        coset_supported_norm_sq K s hs _ (hrange (groupDelta (a i))))
    _ = ∑ j, ∑ i, ∑' k : K,
        ‖v.adjoint (groupDelta (s j)) (a i * (k : G)⁻¹)‖ ^ (2 : ℕ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      apply tsum_congr
      intro k
      rw [right_equivariant_adjoint_coefficient_norm v (k : G) (a i) (s j) (hv k)]
    _ ≤ _ := Finset.sum_le_sum (fun j _ => coset_coefficients_sq_sum_le K a ha _)

theorem finite_coset_bessel_contraction (K : Subgroup G) {I J : Type*}
    [Fintype I] [Fintype J] (a : I → G) (s : J → G)
    (ha : Function.Injective (fun p : I × K => a p.1 * (p.2 : G)))
    (hs : Function.Injective (fun p : J × K => s p.1 * (p.2 : G)))
    (v : GroupHilbert G →L[ℂ] GroupHilbert G) (hvn : ‖v‖ ≤ 1)
    (hv : ∀ k : K, v.comp (rightRegularOperator (k : G)) =
      (rightRegularOperator (k : G)).comp v)
    (hrange : ∀ ξ, Function.support (v ξ) ⊆
      Set.range (fun p : J × K => s p.1 * (p.2 : G))) :
    (∑ i, ‖v (groupDelta (a i))‖ ^ (2 : ℕ)) ≤
      ∑ j, ‖v.adjoint (groupDelta (s j))‖ ^ (2 : ℕ) ∧
      (∑ j, ‖v.adjoint (groupDelta (s j))‖ ^ (2 : ℕ)) ≤ Fintype.card J :=
  ⟨finite_coset_bessel K a s ha hs v hv hrange, contraction_adjoint_delta_sum_le_card v hvn s⟩

theorem coset_coordinates_injective_of_distinct (K : Subgroup G) {I : Type*} (a : I → G)
    (ha : ∀ i j, (a i)⁻¹ * a j ∈ K → i = j) :
    Function.Injective (fun p : I × K => a p.1 * (p.2 : G)) := by
  rintro ⟨i, k⟩ ⟨j, l⟩ he
  change a i * (k : G) = a j * (l : G) at he
  have heq : (a i)⁻¹ * a j = (k : G) * (l : G)⁻¹ := by
    calc
      _ = (a i)⁻¹ * (a j * (l : G)) * (l : G)⁻¹ := by group
      _ = _ := by rw [← he]; group
  have hij : i = j := ha i j (heq ▸ K.mul_mem k.property (K.inv_mem l.property))
  subst j
  have hkl : k = l := Subtype.ext (mul_left_cancel he)
  subst l
  rfl

omit [Group G] in
theorem coordinateProjection_fix_iff_support (S : Set G) (ξ : GroupHilbert G) :
    coordinateProjection S ξ = ξ ↔ Function.support ξ ⊆ S := by
  constructor
  · intro h g hg
    by_contra hn
    have he := congrArg (fun v : GroupHilbert G => v g) h
    have hz : ξ g = 0 := by simpa [coordinateProjection_apply, hn] using he.symm
    exact hg hz
  · intro h
    apply lp.ext
    funext g
    by_cases hg : g ∈ S
    · simp [coordinateProjection_apply, hg]
    · have hz : ξ g = 0 := by
        by_contra hn
        exact hg (h hn)
      simp [coordinateProjection_apply, hg, hz]

noncomputable def finiteRightCosetProjection (K : Subgroup G) (J : Finset G) :
    GroupHilbert G →L[ℂ] GroupHilbert G :=
  coordinateProjection (Set.range (fun p : J × K => (p.1 : G) * (p.2 : G)))

theorem finite_coset_bessel_finset (K : Subgroup G) (A J : Finset G)
    (hA : ∀ r ∈ A, ∀ t ∈ A, r⁻¹ * t ∈ K → r = t)
    (hJ : ∀ s ∈ J, ∀ t ∈ J, s⁻¹ * t ∈ K → s = t)
    (v : GroupHilbert G →L[ℂ] GroupHilbert G) (hvn : ‖v‖ ≤ 1)
    (hv : ∀ k : K, v.comp (rightRegularOperator (k : G)) =
      (rightRegularOperator (k : G)).comp v)
    (hrange : Set.range v ⊆ Set.range (finiteRightCosetProjection K J)) :
    (∑ r ∈ A, ‖v (groupDelta r)‖ ^ (2 : ℕ)) ≤
      ∑ s ∈ J, ‖v.adjoint (groupDelta s)‖ ^ (2 : ℕ) ∧
      (∑ s ∈ J, ‖v.adjoint (groupDelta s)‖ ^ (2 : ℕ)) ≤ J.card := by
  have ha := coset_coordinates_injective_of_distinct K (fun r : A => (r : G))
    (fun r t h => Subtype.ext (hA r r.property t t.property h))
  have hs := coset_coordinates_injective_of_distinct K (fun s : J => (s : G))
    (fun s t h => Subtype.ext (hJ s s.property t t.property h))
  have hr (ξ : GroupHilbert G) : Function.support (v ξ) ⊆
      Set.range (fun p : J × K => (p.1 : G) * (p.2 : G)) := by
    obtain ⟨η, hη⟩ := hrange ⟨ξ, rfl⟩
    apply (coordinateProjection_fix_iff_support _ _).mp
    rw [← hη]
    exact DFunLike.congr_fun (coordinateProjection_idempotent _) η
  have h := finite_coset_bessel_contraction K (fun r : A => (r : G))
    (fun s : J => (s : G)) ha hs v hvn hv hr
  rw [← Finset.sum_coe_sort A (fun r => ‖v (groupDelta r)‖ ^ (2 : ℕ)),
    ← Finset.sum_coe_sort J (fun s => ‖v.adjoint (groupDelta s)‖ ^ (2 : ℕ))]
  simpa only [Fintype.card_coe] using h

end FreeComplements
