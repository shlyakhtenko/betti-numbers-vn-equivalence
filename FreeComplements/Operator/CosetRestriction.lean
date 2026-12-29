import FreeComplements.Operator.CosetBessel
import FreeComplements.Operator.PolarEquivariance

/-!
# The finite-coset obstruction for invariant subspaces

Blueprint AZ03: an infinite-index subgroup cannot capture a nonzero closed
right-invariant subspace by injective restriction to finitely many cosets.
-/

namespace FreeComplements
open Complementation
variable {G : Type*} [Group G]

theorem finite_coset_union_mul_mem (K : Subgroup G) (J : Finset G) (g : G) (k : K) :
    g * (k : G) ∈ Set.range (fun p : J × K => (p.1 : G) * (p.2 : G)) ↔
      g ∈ Set.range (fun p : J × K => (p.1 : G) * (p.2 : G)) := by
  constructor
  · rintro ⟨⟨s, l⟩, h⟩
    refine ⟨(s, l * k⁻¹), ?_⟩
    change (s : G) * ((l : G) * (k : G)⁻¹) = g
    change (s : G) * (l : G) = g * (k : G) at h
    rw [← mul_assoc, h, mul_inv_cancel_right]
  · rintro ⟨⟨s, l⟩, rfl⟩
    exact ⟨(s, l * k), (mul_assoc _ _ _).symm⟩

theorem finiteRightCosetProjection_commute (K : Subgroup G) (J : Finset G) (k : K) :
    (finiteRightCosetProjection K J).comp (rightRegularOperator (k : G)) =
      (rightRegularOperator (k : G)).comp (finiteRightCosetProjection K J) := by
  ext ξ g
  change coordinateProjection _ (rightRegular (k : G) ξ) g =
    rightRegular (k : G) (coordinateProjection _ ξ) g
  simp only [coordinateProjection_apply, rightRegular_apply]
  by_cases hg : g ∈ Set.range (fun p : J × K => (p.1 : G) * (p.2 : G))
  · simp only [Set.indicator_of_mem hg,
      Set.indicator_of_mem ((finite_coset_union_mul_mem K J g k).mpr hg)]
  · simp only [Set.indicator_of_notMem hg,
      Set.indicator_of_notMem (mt (finite_coset_union_mul_mem K J g k).mp hg)]

theorem finiteRightCosetProjection_closed_range (K : Subgroup G) (J : Finset G) :
    IsClosed ((finiteRightCosetProjection K J).range : Set (GroupHilbert G)) :=
  ContinuousLinearMap.IsIdempotentElem.isClosed_range (coordinateProjection_idempotent _)

theorem right_equivariant_delta_norm (P : GroupHilbert G →L[ℂ] GroupHilbert G)
    (hP : ∀ g : G, P.comp (rightRegularOperator g) = (rightRegularOperator g).comp P)
    (r : G) : ‖P (groupDelta r)‖ = ‖P (groupDelta (1 : G))‖ := by
  have h := DFunLike.congr_fun (hP r⁻¹) (groupDelta (1 : G))
  change P (rightRegular r⁻¹ (groupDelta 1)) = rightRegular r⁻¹ (P (groupDelta 1)) at h
  simpa only [rightRegular_delta, inv_inv, one_mul, LinearIsometryEquiv.norm_map] using
    congrArg norm h

omit [Group G] in
theorem restriction_polar_norm (V : Submodule ℂ (GroupHilbert G)) [CompleteSpace V]
    (Q : GroupHilbert G →L[ℂ] GroupHilbert G) (hQ : Set.InjOn Q V)
    (ξ : GroupHilbert G) :
    ‖polarOperator (Q.comp V.starProjection) ξ‖ = ‖V.starProjection ξ‖ := by
  have hm : (operatorModulus (Q.comp V.starProjection)).range.topologicalClosure = V := by
    rw [operatorModulus_range_closure, projection_restriction_ker V Q hQ,
      V.orthogonal_orthogonal]
  rw [polarOperator_norm_apply]
  change ‖(operatorModulus (Q.comp V.starProjection)).range.topologicalClosure.starProjection ξ‖ = _
  simp only [hm]

theorem right_equivariant_zero_of_delta_one (P : GroupHilbert G →L[ℂ] GroupHilbert G)
    (hP : ∀ g : G, P.comp (rightRegularOperator g) = (rightRegularOperator g).comp P)
    (h0 : P (groupDelta (1 : G)) = 0) : P = 0 := by
  apply ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr (groupDelta_dense_span G))
  rintro _ ⟨g, rfl⟩
  change P (groupDelta g) = 0
  apply norm_eq_zero.mp
  rw [right_equivariant_delta_norm P hP, h0, norm_zero]

theorem finite_coset_restriction_polar (K : Subgroup G) (J : Finset G)
    (V : Submodule ℂ (GroupHilbert G)) [CompleteSpace V]
    (hV : ∀ g : G, Set.MapsTo (rightRegularOperator g) V V)
    (hQ : Set.InjOn (finiteRightCosetProjection K J) V) :
    let v := polarOperator ((finiteRightCosetProjection K J).comp V.starProjection)
    ‖v‖ ≤ 1 ∧
    (∀ k : K, v.comp (rightRegularOperator (k : G)) =
      (rightRegularOperator (k : G)).comp v) ∧
    Set.range v ⊆ Set.range (finiteRightCosetProjection K J) ∧
    (∀ r : G, ‖v (groupDelta r)‖ = ‖V.starProjection (groupDelta (1 : G))‖) := by
  dsimp only
  refine ⟨polarOperator_norm_le _, ?_, ?_, ?_⟩
  · apply polarOperator_right_equivariant
    intro k
    exact (show Commute (finiteRightCosetProjection K J) (rightRegularOperator (k : G)) from
      finiteRightCosetProjection_commute K J k).mul_left
      (right_invariant_starProjection_commute V hV k)
  · apply polarOperator_range_le _ (finiteRightCosetProjection K J).range
      (finiteRightCosetProjection_closed_range K J)
    rintro _ ⟨ξ, rfl⟩
    exact ⟨V.starProjection ξ, rfl⟩
  · intro r
    rw [restriction_polar_norm V _ hQ]
    exact right_equivariant_delta_norm _ (right_invariant_starProjection_commute V hV) r

theorem finite_coset_capture_bound (K : Subgroup G) (A J : Finset G)
    (hA : ∀ r ∈ A, ∀ t ∈ A, r⁻¹ * t ∈ K → r = t)
    (hJ : ∀ s ∈ J, ∀ t ∈ J, s⁻¹ * t ∈ K → s = t)
    (V : Submodule ℂ (GroupHilbert G)) [CompleteSpace V]
    (hV : ∀ g : G, Set.MapsTo (rightRegularOperator g) V V)
    (hQ : Set.InjOn (finiteRightCosetProjection K J) V) :
    (A.card : ℝ) * ‖V.starProjection (groupDelta (1 : G))‖ ^ 2 ≤ J.card := by
  obtain ⟨hvn, hv, hr, hn⟩ := finite_coset_restriction_polar K J V hV hQ
  have h := finite_coset_bessel_finset K A J hA hJ _ hvn hv hr
  simpa only [hn, Finset.sum_const, nsmul_eq_mul] using h.1.trans h.2

theorem exists_distinct_coset_finset (K : Subgroup G) [Infinite (G ⧸ K)] (n : ℕ) :
    ∃ A : Finset G, A.card = n ∧ (∀ r ∈ A, ∀ t ∈ A, r⁻¹ * t ∈ K → r = t) := by
  classical
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq (G ⧸ K) n
  refine ⟨s.image Quotient.out, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ Quotient.out_injective, hs]
  · intro r hr t ht hrt
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht
    have h : a = b := by
      simpa only [QuotientGroup.out_eq'] using (QuotientGroup.eq.mpr hrt)
    exact congrArg Quotient.out h

theorem invariant_subspace_finite_coset_obstruction (K : Subgroup G)
    [Infinite (G ⧸ K)] (J : Finset G)
    (hJ : ∀ s ∈ J, ∀ t ∈ J, s⁻¹ * t ∈ K → s = t)
    (V : Submodule ℂ (GroupHilbert G)) [CompleteSpace V]
    (hV : ∀ g : G, Set.MapsTo (rightRegularOperator g) V V)
    (hQ : Set.InjOn (finiteRightCosetProjection K J) V) : V = ⊥ := by
  by_contra hV0
  have hp : V.starProjection ≠ 0 := by
    intro hp
    apply hV0
    rw [← V.range_starProjection, hp]
    exact LinearMap.range_zero
  have hd : V.starProjection (groupDelta (1 : G)) ≠ 0 := by
    intro hd
    exact hp (right_equivariant_zero_of_delta_one _
      (right_invariant_starProjection_commute V hV) hd)
  have ha : 0 < ‖V.starProjection (groupDelta (1 : G))‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hd)
  obtain ⟨n, hn⟩ := exists_nat_gt ((J.card : ℝ) / ‖V.starProjection (groupDelta (1 : G))‖ ^ 2)
  obtain ⟨A, hAn, hA⟩ := exists_distinct_coset_finset K n
  have hb := finite_coset_capture_bound K A J hA hJ V hV hQ
  rw [hAn] at hb
  exact (not_lt_of_ge hb) ((div_lt_iff₀ ha).mp hn)

theorem closed_invariant_subspace_finite_coset_obstruction (K : Subgroup G)
    [Infinite (G ⧸ K)] (J : Finset G)
    (hJ : ∀ s ∈ J, ∀ t ∈ J, s⁻¹ * t ∈ K → s = t)
    (V : Submodule ℂ (GroupHilbert G)) (hclosed : IsClosed (V : Set (GroupHilbert G)))
    (hV : ∀ g : G, Set.MapsTo (rightRegularOperator g) V V)
    (hQ : Set.InjOn (finiteRightCosetProjection K J) V) : V = ⊥ := by
  letI completeV : CompleteSpace V := hclosed.isComplete.completeSpace_coe
  exact invariant_subspace_finite_coset_obstruction K J hJ V hV hQ

end FreeComplements
