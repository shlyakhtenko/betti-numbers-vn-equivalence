import FreeComplements.Operator.PolarSupport
import Complementation.Operator.RegularAdjoint
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# Equivariance of the concrete polar factor

Commutation is proved on the modulus range, extended by continuity, and combined
with vanishing on the kernel. The subgroup endpoint uses actual right translations.
-/

namespace FreeComplements
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem operatorModulus_commute (T U : E →L[ℂ] E)
    (hT : Commute T U) (hA : Commute T.adjoint U) :
    Commute (operatorModulus T) U := by
  rw [operatorModulus, CFC.sqrt_eq_cfc]
  exact (hA.mul_left hT).cfc_nnreal _

theorem polarOperator_zero_on_ker (T : E →L[ℂ] E) (x : E) (hx : T x = 0) :
    polarOperator T x = 0 := by
  apply norm_eq_zero.mp
  rw [polarOperator_norm_apply]
  have h : x ∈ (operatorModulus T).range.topologicalClosureᗮ := by
    rw [operatorModulus_range_closure, T.ker.orthogonal_orthogonal]
    exact hx
  rw [Submodule.orthogonalProjection_eq_zero_iff.mpr h, norm_zero]

theorem polarOperator_commute_on_range (T U : E →L[ℂ] E)
    (hT : Commute T U) (hA : Commute T.adjoint U) (x : E) :
    polarOperator T (U (operatorModulus T x)) = U (polarOperator T (operatorModulus T x)) := by
  have hm := DFunLike.congr_fun (operatorModulus_commute T U hT hA).eq x
  have ht := DFunLike.congr_fun hT.eq x
  have hv (y : E) := DFunLike.congr_fun (polarOperator_modulus T) y
  change operatorModulus T (U x) = U (operatorModulus T x) at hm
  change T (U x) = U (T x) at ht
  change ∀ y, polarOperator T (operatorModulus T y) = T y at hv
  rw [← hm, hv, hv, ht]

theorem polarOperator_commute (T U : E →L[ℂ] E)
    (hT : Commute T U) (hA : Commute T.adjoint U) :
    Commute (polarOperator T) U := by
  have hr : Set.EqOn ((polarOperator T).comp U) (U.comp (polarOperator T))
      (Set.range (operatorModulus T)) := by
    rintro _ ⟨x, rfl⟩
    exact polarOperator_commute_on_range T U hT hA x
  have hc := hr.closure ((polarOperator T).comp U).continuous
    (U.comp (polarOperator T)).continuous
  change (polarOperator T).comp U = U.comp (polarOperator T)
  ext x
  let M := (operatorModulus T).range.topologicalClosure
  let P := M.starProjection
  have hz : T (x - P x) = 0 := by
    have hz := M.sub_starProjection_mem_orthogonal x
    have he : Mᗮ = T.ker := by
      dsimp [M]
      rw [operatorModulus_range_closure, T.ker.orthogonal_orthogonal]
    rw [he] at hz
    exact hz
  have huz : T (U (x - P x)) = 0 := by
    have ht := DFunLike.congr_fun hT.eq (x - P x)
    change T (U (x - P x)) = U (T (x - P x)) at ht
    rw [ht, hz, map_zero]
  have hk : polarOperator T (U (x - P x)) = U (polarOperator T (x - P x)) := by
    rw [polarOperator_zero_on_ker T _ huz, polarOperator_zero_on_ker T _ hz, map_zero]
  have hp := hc (M.starProjection_apply_mem x)
  change polarOperator T (U (P x)) = U (polarOperator T (P x)) at hp
  change polarOperator T (U x) = U (polarOperator T x)
  calc
    _ = polarOperator T (U ((x - P x) + P x)) := by rw [sub_add_cancel]
    _ = U (polarOperator T ((x - P x) + P x)) := by
      simp only [map_add]
      rw [hk, hp]
    _ = _ := by rw [sub_add_cancel]

omit [CompleteSpace E] in
theorem starProjection_commute_of_invariant (V : Submodule ℂ E) [CompleteSpace V]
    (U : E ≃ₗᵢ[ℂ] E) (hU : Set.MapsTo U V V) (hUi : Set.MapsTo U.symm V V) :
    Commute V.starProjection U.toLinearIsometry.toContinuousLinearMap := by
  have hm : V.map U.toLinearIsometry.toLinearMap = V := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hU hy
    · intro hx
      exact ⟨U.symm x, hUi hx, U.apply_symm_apply x⟩
  ext x
  letI mapProjection : (V.map U.toLinearIsometry.toLinearMap).HasOrthogonalProjection :=
    hm.symm ▸ (inferInstance : V.HasOrthogonalProjection)
  have h := U.toLinearIsometry.map_starProjection V x
  simpa only [hm] using h.symm

omit [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] in
theorem polarOperator_right_equivariant {G : Type*} [Group G] (K : Subgroup G)
    (T : Complementation.GroupHilbert G →L[ℂ] Complementation.GroupHilbert G)
    (hT : ∀ k : K, T.comp (Complementation.rightRegularOperator (k : G)) =
      (Complementation.rightRegularOperator (k : G)).comp T) (k : K) :
    (polarOperator T).comp (Complementation.rightRegularOperator (k : G)) =
      (Complementation.rightRegularOperator (k : G)).comp (polarOperator T) := by
  apply polarOperator_commute T _ (hT k)
  have h : Commute T (Complementation.rightRegularOperator ((k⁻¹ : K) : G)) := hT k⁻¹
  simpa only [ContinuousLinearMap.star_eq_adjoint,
    Complementation.rightRegularOperator_adjoint, Subgroup.coe_inv, inv_inv] using h.star_star

omit [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] in
theorem right_invariant_starProjection_commute {G : Type*} [Group G]
    (V : Submodule ℂ (Complementation.GroupHilbert G)) [CompleteSpace V]
    (hV : ∀ g : G, Set.MapsTo (Complementation.rightRegularOperator g) V V) (g : G) :
    V.starProjection.comp (Complementation.rightRegularOperator g) =
      (Complementation.rightRegularOperator g).comp V.starProjection := by
  apply starProjection_commute_of_invariant V (Complementation.rightRegular g) (hV g)
  have hi : (Complementation.rightRegular g).symm.toLinearIsometry.toContinuousLinearMap =
      Complementation.rightRegularOperator g⁻¹ := by
    rw [← Complementation.rightRegularOperator_adjoint]
    exact (Complementation.rightRegular g).adjoint_eq_symm.symm
  intro x hx
  exact (hi ▸ hV g⁻¹) hx

end FreeComplements
