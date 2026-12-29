import CStarAbsorption.DerivationCyclicRestriction

/-! # Star generation of the polynomial core -/
namespace CStarAbsorption
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

theorem polynomialRegular_adjoin (G : Type*) [Group G] :
    StarAlgebra.adjoin ℂ (Set.range (polynomialRegular (G := G))) = ⊤ := by
  apply StarSubalgebra.eq_top_iff.mpr
  intro a
  exact StarAlgebra.adjoin_induction_subtype (s := Set.range (regularElement (G := G))) a
    (fun x hx => by
      obtain ⟨g, rfl⟩ := hx
      exact StarAlgebra.subset_adjoin ℂ _ (Set.mem_range_self g))
    (fun r => (StarAlgebra.adjoin ℂ _).algebraMap_mem r)
    (fun _ _ hx hy => (StarAlgebra.adjoin ℂ _).add_mem hx hy)
    (fun _ _ hx hy => (StarAlgebra.adjoin ℂ _).mul_mem hx hy)
    (fun _ hx => (StarAlgebra.adjoin ℂ _).star_mem' hx)

attribute [local irreducible] reducedPolynomialCore

theorem polynomialRegular_mem_of_free_generators {ι : Type*}
    (S : StarSubalgebra ℂ (reducedPolynomialCore (FreeGroup ι)))
    (h : ∀ i : ι, polynomialRegular (FreeGroup.of i) ∈ S) (g : FreeGroup ι) :
    polynomialRegular g ∈ S :=
  FreeGroup.induction_on g
    ((polynomialRegular_one (FreeGroup ι)).symm ▸ S.one_mem) h
    (fun i hi => polynomialRegular_star (FreeGroup.of i) ▸ S.star_mem' hi)
    (fun a b ha hb => (polynomialRegular_mul a b).symm ▸ S.mul_mem ha hb)

theorem freePolynomialCore_eq_top {ι : Type*}
    (S : StarSubalgebra ℂ (reducedPolynomialCore (FreeGroup ι)))
    (h : ∀ i : ι, polynomialRegular (FreeGroup.of i) ∈ S) : S = ⊤ := by
  apply top_unique
  rw [← polynomialRegular_adjoin (FreeGroup ι)]
  exact StarAlgebra.adjoin_le
    (Set.forall_mem_range.mpr (polynomialRegular_mem_of_free_generators S h))

theorem freePolynomialCore_relative_generation {ι : Type*} (i : ι) :
    StarAlgebra.adjoin ℂ
      ((StarAlgebra.adjoin ℂ
        (Set.range (fun k : {k : ι // k ≠ i} => polynomialRegular (FreeGroup.of k.val))) :
          Set (reducedPolynomialCore (FreeGroup ι))) ∪
        {polynomialRegular (FreeGroup.of i)}) = ⊤ := by
  apply freePolynomialCore_eq_top
  intro k
  by_cases hki : k = i
  · subst k
    exact StarAlgebra.subset_adjoin ℂ _ (Set.mem_union_right _ (Set.mem_singleton _))
  · exact StarAlgebra.subset_adjoin ℂ _ (Set.mem_union_left _
      (StarAlgebra.subset_adjoin ℂ _ (Set.mem_range.mpr ⟨⟨k, hki⟩, rfl⟩)))

end CStarAbsorption
