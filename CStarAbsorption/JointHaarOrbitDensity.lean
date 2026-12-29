import CStarAbsorption.JointHaarOrbit
import CStarAbsorption.InvariantOperatorAlgebra

/-! Totality of the actual joint Haar group orbit. -/
namespace CStarAbsorption
open scoped ComplexOrder CStarAlgebra
variable {C J : Type*} {G : Type} [Group G] [CStarAlgebra C]
  [PartialOrder C] [StarOrderedRing C]

noncomputable def jointHaarInvariantAlgebra
    (k : reducedGroupAlgebra G →⋆ₐ[ℂ] C) (X : J → C) (ψ : FaithfulTracialState C)
    (hx : ∀ j, HasStandardSemicircleMoments ψ.positiveMap.toLinearMap (X j)) :
    Subalgebra ℂ C :=
  (invariantOperatorAlgebra (jointHaarOrbitClosedSpan k X ψ hx)).comap
    (traceHilbertRepresentation ψ).toAlgHom

theorem jointHaarInvariantAlgebra_isClosed
    (k : reducedGroupAlgebra G →⋆ₐ[ℂ] C) (X : J → C) (ψ : FaithfulTracialState C)
    (hx : ∀ j, HasStandardSemicircleMoments ψ.positiveMap.toLinearMap (X j)) :
    IsClosed (jointHaarInvariantAlgebra k X ψ hx : Set C) :=
  (invariantOperatorAlgebra_isClosed _ (jointHaarOrbitClosedSpan_isClosed k X ψ hx)).preimage
    (map_continuous (traceHilbertRepresentation ψ))

theorem jointHaar_regular_invariant
    (k : reducedGroupAlgebra G →⋆ₐ[ℂ] C) (X : J → C) (ψ : FaithfulTracialState C)
    (hx : ∀ j, HasStandardSemicircleMoments ψ.positiveMap.toLinearMap (X j)) (g : G) :
    k (regularElement g) ∈ jointHaarInvariantAlgebra k X ψ hx :=
  jointHaarOrbitClosedSpan_invariant k X ψ hx
    (Monoid.CoprodI.of (i := none) (M := haarFactorGroup G J) g)

theorem jointHaar_coefficient_invariant
    (k : reducedGroupAlgebra G →⋆ₐ[ℂ] C) (X : J → C) (ψ : FaithfulTracialState C)
    (hx : ∀ j, HasStandardSemicircleMoments ψ.positiveMap.toLinearMap (X j))
    (b : reducedGroupAlgebra G) : k b ∈ jointHaarInvariantAlgebra k X ψ hx := by
  refine (regularPolynomialInto_dense G).induction_on b
    ((jointHaarInvariantAlgebra_isClosed k X ψ hx).preimage (AddMonoidHomClass.continuous_of_bound k 1
      (by simpa only [one_mul] using NonUnitalStarAlgHom.nnnorm_apply_le k))) ?_
  exact fun p => by
    simpa only [regularPolynomialInto_sum, map_sum, map_smul] using
      (jointHaarInvariantAlgebra k X ψ hx).sum_mem (fun g _ =>
        (jointHaarInvariantAlgebra k X ψ hx).smul_mem
          (jointHaar_regular_invariant k X ψ hx g) (p g))

theorem jointHaar_character_invariant
    (k : reducedGroupAlgebra G →⋆ₐ[ℂ] C) (X : J → C) (ψ : FaithfulTracialState C)
    (hx : ∀ j, HasStandardSemicircleMoments ψ.positiveMap.toLinearMap (X j))
    (j : J) (n : ℤ) :
    standardSemicircleHaar ψ (X j) (hx j) n ∈ jointHaarInvariantAlgebra k X ψ hx :=
  jointHaarOrbitClosedSpan_invariant k X ψ hx
    (Monoid.CoprodI.of (i := some j) (M := haarFactorGroup G J) (Multiplicative.ofAdd n))

theorem jointHaar_generators_invariant
    (k : reducedGroupAlgebra G →⋆ₐ[ℂ] C) (X : J → C) (ψ : FaithfulTracialState C)
    (hx : ∀ j, HasStandardSemicircleMoments ψ.positiveMap.toLinearMap (X j))
    (x : C) (h : x ∈ (k.range : Set C) ∪ Set.range
      (fun j => (standardSemicircleHaarUnitary ψ (X j) (hx j) : C))) :
    x ∈ jointHaarInvariantAlgebra k X ψ hx ∧
      star x ∈ jointHaarInvariantAlgebra k X ψ hx := by
  rcases h with ⟨b, rfl⟩ | ⟨j, rfl⟩
  · exact ⟨jointHaar_coefficient_invariant k X ψ hx b,
      (map_star k b) ▸ jointHaar_coefficient_invariant k X ψ hx (star b)⟩
  · exact ⟨jointHaar_character_invariant k X ψ hx j 1,
      (standardSemicircleHaar_neg ψ (X j) (hx j) 1) ▸
        jointHaar_character_invariant k X ψ hx j (-1)⟩

theorem jointHaar_algebra_invariant
    (k : reducedGroupAlgebra G →⋆ₐ[ℂ] C) (X : J → C) (ψ : FaithfulTracialState C)
    (hx : ∀ j, HasStandardSemicircleMoments ψ.positiveMap.toLinearMap (X j)) :
    (semicircleHaarFamilyAlgebra ψ k.range X hx).toSubalgebra ≤
      jointHaarInvariantAlgebra k X ψ hx := by
  rw [semicircleHaarFamilyAlgebra, StarAlgebra.adjoin_toSubalgebra]
  apply Algebra.adjoin_le
  rintro x (h | h)
  · exact (jointHaar_generators_invariant k X ψ hx x h).1
  · simpa only [star_star] using
      (jointHaar_generators_invariant k X ψ hx (star x) (Set.mem_star.mp h)).2

theorem jointHaar_vacuum_mem_closedSpan
    (k : reducedGroupAlgebra G →⋆ₐ[ℂ] C) (X : J → C) (ψ : FaithfulTracialState C)
    (hx : ∀ j, HasStandardSemicircleMoments ψ.positiveMap.toLinearMap (X j)) :
    traceHilbertInclusion (faithfulTraceOfState ψ) 1 ∈ jointHaarOrbitClosedSpan k X ψ hx :=
  (jointHaarOrbit_one k X ψ hx) ▸ jointHaarOrbit_mem_closedSpan k X ψ hx 1

theorem jointHaarOrbitClosedSpan_eq_top
    (k : reducedGroupAlgebra G →⋆ₐ[ℂ] C) (X : J → C) (ψ : FaithfulTracialState C)
    (hx : ∀ j, HasStandardSemicircleMoments ψ.positiveMap.toLinearMap (X j))
    (hgen : (StarAlgebra.adjoin ℂ ((k.range : Set C) ∪ Set.range X)).topologicalClosure = ⊤) :
    jointHaarOrbitClosedSpan k X ψ hx = ⊤ := by
  apply top_unique
  intro ξ _
  refine (haarFamily_representation_cyclic ψ k.range X hx hgen).induction_on ξ
    (jointHaarOrbitClosedSpan_isClosed k X ψ hx) ?_
  rintro ⟨T, a, ha, rfl⟩
  exact jointHaar_algebra_invariant k X ψ hx ha _
    (jointHaar_vacuum_mem_closedSpan k X ψ hx)

noncomputable def jointHaarOrbitBasis
    (k : reducedGroupAlgebra G →⋆ₐ[ℂ] C) (X : J → C) (ψ : FaithfulTracialState C)
    (hk : ∀ b, ψ.positiveMap (k b) = canonicalTrace G b)
    (hx : ∀ j, HasStandardSemicircleMoments ψ.positiveMap.toLinearMap (X j))
    (hf : FreeFactorFamily (fun a =>
      (indexedFamilyFactorAlgebra k.range X a).toSubalgebra) ψ.positiveMap.toLinearMap)
    (hgen : (StarAlgebra.adjoin ℂ ((k.range : Set C) ∪ Set.range X)).topologicalClosure = ⊤) :
    HilbertBasis (Monoid.CoprodI (haarFactorGroup G J)) ℂ (TraceHilbert (faithfulTraceOfState ψ)) :=
  HilbertBasis.mk (jointHaarOrbit_orthonormal k X ψ hk hx hf)
    (jointHaarOrbitClosedSpan_eq_top k X ψ hx hgen).ge

theorem jointHaarOrbitBasis_apply
    (k : reducedGroupAlgebra G →⋆ₐ[ℂ] C) (X : J → C) (ψ : FaithfulTracialState C)
    (hk : ∀ b, ψ.positiveMap (k b) = canonicalTrace G b)
    (hx : ∀ j, HasStandardSemicircleMoments ψ.positiveMap.toLinearMap (X j))
    (hf : FreeFactorFamily (fun a =>
      (indexedFamilyFactorAlgebra k.range X a).toSubalgebra) ψ.positiveMap.toLinearMap)
    (hgen : (StarAlgebra.adjoin ℂ ((k.range : Set C) ∪ Set.range X)).topologicalClosure = ⊤)
    (g : Monoid.CoprodI (haarFactorGroup G J)) :
    jointHaarOrbitBasis k X ψ hk hx hf hgen g = jointHaarOrbit k X ψ hx g := by
  simp [jointHaarOrbitBasis]

end CStarAbsorption
