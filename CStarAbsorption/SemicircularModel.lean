import CStarAbsorption.ReducedGroup

/-! # Concrete list-space model for adjoining a free semicircular variable

A head and a tail represent a nonempty group list. The creation operator prepends
an identity entry; it does not act by multiplication on the group coordinate.
The free-product law and faithfulness of the vacuum state require further proofs.
-/

namespace CStarAbsorption

open Complementation

abbrev ListWord (G : Type*) := G × List G
noncomputable abbrev ListHilbert (G : Type*) := GroupHilbert (ListWord G)

noncomputable def basisInjection {I : Type*} (f : I → I) (hf : Function.Injective f) :
    GroupHilbert I →ₗᵢ[ℂ] GroupHilbert I :=
  ((groupDelta_orthonormal I).comp f hf).orthogonalFamily.linearIsometry

theorem basisInjection_delta {I : Type*} (f : I → I) (hf : Function.Injective f) (i : I) :
    basisInjection f hf (groupDelta i) = groupDelta (f i) := by
  classical
  simp [basisInjection, groupDelta_eq_single, LinearIsometry.toSpanSingleton_apply]

def prependIdentity {G : Type*} [One G] (w : ListWord G) : ListWord G :=
  (1, w.1 :: w.2)

theorem prependIdentity_injective (G : Type*) [One G] :
    Function.Injective (prependIdentity (G := G)) := by
  intro x y h
  simpa [prependIdentity, Prod.ext_iff] using h

noncomputable def creation (G : Type*) [One G] : ListHilbert G →L[ℂ] ListHilbert G :=
  (basisInjection prependIdentity (prependIdentity_injective G)).toContinuousLinearMap

theorem creation_delta {G : Type*} [One G] (w : ListWord G) :
    creation G (groupDelta w) = groupDelta (prependIdentity w) :=
  basisInjection_delta prependIdentity (prependIdentity_injective G) w

noncomputable def semicircularOperator (G : Type*) [One G] :
    ListHilbert G →L[ℂ] ListHilbert G := creation G + star (creation G)

theorem semicircularOperator_selfadjoint (G : Type*) [One G] :
    star (semicircularOperator G) = semicircularOperator G := by
  simp [semicircularOperator, add_comm]

noncomputable def vacuum (G : Type*) [One G] : ListHilbert G :=
  groupDelta (1, [])

theorem creation_norm_map {G : Type*} [One G] (ξ : ListHilbert G) :
    ‖creation G ξ‖ = ‖ξ‖ :=
  (basisInjection prependIdentity (prependIdentity_injective G)).norm_map ξ

theorem creation_norm (G : Type*) [One G] : ‖creation G‖ = 1 := by
  haveI : Nontrivial (ListHilbert G) := ⟨⟨vacuum G, 0, by
    intro h
    have := groupDelta_norm ((1 : G), ([] : List G))
    change ‖vacuum G‖ = 1 at this
    simp [h] at this⟩⟩
  exact (basisInjection prependIdentity (prependIdentity_injective G)).norm_toContinuousLinearMap

theorem semicircularOperator_norm_le (G : Type*) [One G] :
    ‖semicircularOperator G‖ ≤ 2 := by
  simpa [semicircularOperator, ContinuousLinearMap.star_eq_adjoint, creation_norm, one_add_one_eq_two] using
    norm_add_le (creation G) (star (creation G))

theorem annihilation_singleton {G : Type*} [One G] (g : G) :
    star (creation G) (groupDelta (g, [])) = 0 := by
  classical
  apply groupHilbert_ext
  intro w
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    creation_delta, groupDelta_inner]
  simp [groupDelta_eq_single, lp.single_apply, prependIdentity]

noncomputable def listLeft (G : Type*) [Group G] (g : G) :
    ListHilbert G →L[ℂ] ListHilbert G :=
  (hilbertPermutation ((Equiv.mulLeft g).prodCongr (Equiv.refl (List G)))).toLinearIsometry.toContinuousLinearMap

theorem listLeft_delta {G : Type*} [Group G] (g : G) (w : ListWord G) :
    listLeft G g (groupDelta w) = groupDelta (g * w.1, w.2) :=
  hilbertPermutation_delta _ w

theorem annihilation_creation (G : Type*) [One G] :
    star (creation G) * creation G = 1 := by
  exact (ContinuousLinearMap.norm_map_iff_adjoint_comp_self (creation G)).mp creation_norm_map

theorem annihilation_prepend {G : Type*} [One G] (w : ListWord G) :
    star (creation G) (groupDelta (prependIdentity w)) = groupDelta w := by
  rw [← creation_delta, ← ContinuousLinearMap.mul_apply, annihilation_creation,
    ContinuousLinearMap.one_apply]

theorem annihilation_nonidentity {G : Type*} [One G] (g : G) (hg : g ≠ 1) (t : List G) :
    star (creation G) (groupDelta (g, t)) = 0 := by
  classical
  apply groupHilbert_ext
  intro w
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    creation_delta, groupDelta_inner]
  simp [groupDelta_eq_single, lp.single_apply, prependIdentity, hg]

theorem listOperator_ext {G : Type*}
    {a b : ListHilbert G →L[ℂ] ListHilbert G}
    (h : ∀ w, a (groupDelta w) = b (groupDelta w)) : a = b := by
  apply ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr (groupDelta_dense_span (ListWord G)))
  rintro _ ⟨w, rfl⟩
  exact h w

theorem listLeft_mul {G : Type*} [Group G] (g h : G) :
    listLeft G (g * h) = listLeft G g * listLeft G h := by
  apply listOperator_ext
  intro w
  simp only [ContinuousLinearMap.mul_apply, listLeft_delta, mul_assoc]

theorem listLeft_one (G : Type*) [Group G] : listLeft G 1 = 1 := by
  apply listOperator_ext
  intro w
  simp only [listLeft_delta, one_mul, Prod.eta, ContinuousLinearMap.one_apply]

theorem creation_group_covariance {G : Type*} [Group G] [DecidableEq G] (g : G) :
    star (creation G) * listLeft G g * creation G =
      (if g = 1 then 1 else 0) := by
  apply listOperator_ext
  intro w
  by_cases hg : g = 1
  · subst g
    simpa only [ContinuousLinearMap.mul_apply, creation_delta, listLeft_delta,
      prependIdentity, one_mul, if_pos, ContinuousLinearMap.one_apply] using
      annihilation_prepend w
  · simpa only [ContinuousLinearMap.mul_apply, creation_delta, listLeft_delta,
      prependIdentity, mul_one, if_neg hg, ContinuousLinearMap.zero_apply] using
      annihilation_nonidentity g hg (w.1 :: w.2)

noncomputable def extensionAlgebra (G : Type*) [Group G] :
    StarSubalgebra ℂ (ListHilbert G →L[ℂ] ListHilbert G) :=
  (StarAlgebra.adjoin ℂ
    (Set.range (listLeft G) ∪ {semicircularOperator G})).topologicalClosure

instance (G : Type*) [Group G] : CompleteSpace (extensionAlgebra G) :=
  inferInstanceAs (CompleteSpace (StarAlgebra.adjoin ℂ
    (Set.range (listLeft G) ∪ {semicircularOperator G})).topologicalClosure)

end CStarAbsorption
