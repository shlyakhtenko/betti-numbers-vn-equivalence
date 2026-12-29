import CStarAbsorption.IntrinsicStageGeneration

/-! Restriction of semicircle functional calculus to actual generated stages. -/
namespace CStarAbsorption
open scoped CStarAlgebra

theorem semicircleCoordinate_elemental_top :
    StarAlgebra.elemental ℂ semicircleComplexCoordinate = ⊤ := by
  apply top_unique
  intro f hf
  refine (StarAlgebra.elemental.isClosed ℂ semicircleComplexCoordinate).closure_subset_iff.mpr
    (show Set.range intervalComplexPolynomial ⊆
      (StarAlgebra.elemental ℂ semicircleComplexCoordinate : Set _) from ?_)
    (intervalComplexPolynomial_dense PUnit.{1} f)
  exact (show (Polynomial.aeval semicircleComplexCoordinate).range ≤
      (StarAlgebra.elemental ℂ semicircleComplexCoordinate).toSubalgebra from
    (Algebra.adjoin_singleton_eq_range_aeval ℂ semicircleComplexCoordinate) ▸
      Algebra.adjoin_le (Set.singleton_subset_iff.mpr
        (StarAlgebra.elemental.self_mem ℂ semicircleComplexCoordinate)))

variable {C : Type*} [CStarAlgebra C]

theorem semicircleHom_mem_closed (j : C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C)
    (N : StarSubalgebra ℂ C) (hN : IsClosed (N : Set C))
    (hx : j semicircleComplexCoordinate ∈ N) (f : C(SemicircleInterval, ℂ)) : j f ∈ N :=
  (StarAlgebra.elemental.le_of_mem
    (show IsClosed (N.comap j : Set C(SemicircleInterval, ℂ)) from
      hN.preimage (map_continuous j)) hx)
    ((congrArg (fun S : StarSubalgebra ℂ C(SemicircleInterval, ℂ) => f ∈ S)
      semicircleCoordinate_elemental_top).mpr (show f ∈ (⊤ : StarSubalgebra ℂ _) from trivial))

theorem semicircleHom_range_le_elemental (j : C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C) :
    j.range ≤ StarAlgebra.elemental ℂ (j semicircleComplexCoordinate) :=
  fun _ ⟨f, hf⟩ => hf ▸ semicircleHom_mem_closed j _
    (StarAlgebra.elemental.isClosed ℂ _) (StarAlgebra.elemental.self_mem ℂ _) f

noncomputable def semicircleHomRestrict (j : C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C)
    (N : StarSubalgebra ℂ C) (hN : IsClosed (N : Set C))
    (hx : j semicircleComplexCoordinate ∈ N) : C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] N :=
  j.codRestrict N (semicircleHom_mem_closed j N hN hx)

theorem semicircleHomRestrict_coordinate (j : C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C)
    (N : StarSubalgebra ℂ C) (hN : IsClosed (N : Set C))
    (hx : j semicircleComplexCoordinate ∈ N) :
    semicircleHomRestrict j N hN hx semicircleComplexCoordinate = ⟨j semicircleComplexCoordinate, hx⟩ := rfl

theorem semicircleHom_range_closure (j : C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C) :
    j.range.topologicalClosure = StarAlgebra.elemental ℂ (j semicircleComplexCoordinate) :=
  le_antisymm
    (StarSubalgebra.topologicalClosure_minimal (semicircleHom_range_le_elemental j)
      (StarAlgebra.elemental.isClosed ℂ _))
    (StarAlgebra.elemental.le_of_mem isClosed_closure (subset_closure ⟨_, rfl⟩))

theorem semicircleHomRestrict_free (j : C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C)
    (L N : StarSubalgebra ℂ C) (hN : IsClosed (N : Set C))
    (hx : j semicircleComplexCoordinate ∈ N) (φ : C →ₗ[ℂ] ℂ)
    (hf : FreeFactorFamily (fun b : Bool => if b then L.toSubalgebra
      else (StarAlgebra.elemental ℂ (j semicircleComplexCoordinate)).toSubalgebra) φ) :
    FreeFactorFamily (fun b : Bool => if b then (L.comap N.subtype).toSubalgebra
      else (semicircleHomRestrict j N hN hx).range.toSubalgebra)
      (φ.comp N.subtype.toAlgHom.toLinearMap) := by
  refine freeFactorFamily_pullback N.subtype.toAlgHom _ _ φ ?_ hf
  intro b a ha
  cases b
  · exact (show a.val ∈ StarAlgebra.elemental ℂ (j semicircleComplexCoordinate) from
      match ha with
      | ⟨f, hf⟩ => (congrArg Subtype.val hf) ▸
          semicircleHom_range_le_elemental j (show j f ∈ j.range from ⟨f, rfl⟩))
  · exact ha

theorem semicircleHomRestrict_generation (j : C(SemicircleInterval, ℂ) →⋆ₐ[ℂ] C)
    (L N : StarSubalgebra ℂ C) (hN : IsClosed (N : Set C)) (hLN : L ≤ N)
    (hx : j semicircleComplexCoordinate ∈ N)
    (hgen : (StarAlgebra.adjoin ℂ ((L : Set C) ∪ {j semicircleComplexCoordinate})).topologicalClosure = N) :
    (StarAlgebra.adjoin ℂ ((L.comap N.subtype : Set N) ∪
      {semicircleHomRestrict j N hN hx semicircleComplexCoordinate})).topologicalClosure = ⊤ :=
  intrinsic_closed_generation L N hN hLN _ hgen

end CStarAbsorption
