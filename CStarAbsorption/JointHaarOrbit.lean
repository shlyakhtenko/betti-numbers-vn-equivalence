import CStarAbsorption.JointHaarRepresentation
import CStarAbsorption.HaarFamilyGeneration
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-! The actual indexed Haar group orbit in the original faithful trace-GNS space. -/
namespace CStarAbsorption
open scoped ComplexOrder CStarAlgebra
variable {C J : Type*} {G : Type} [Group G] [CStarAlgebra C]
  [PartialOrder C] [StarOrderedRing C]

noncomputable def jointHaarOrbit
    (k : reducedGroupAlgebra G →⋆ₐ[ℂ] C) (X : J → C) (ψ : FaithfulTracialState C)
    (hx : ∀ j, HasStandardSemicircleMoments ψ.positiveMap.toLinearMap (X j))
    (g : Monoid.CoprodI (haarFactorGroup G J)) : TraceHilbert (faithfulTraceOfState ψ) :=
  traceHilbertInclusion (faithfulTraceOfState ψ) (jointHaarRepresentation k X ψ hx g)

theorem jointHaarRepresentation_star
    (k : reducedGroupAlgebra G →⋆ₐ[ℂ] C) (X : J → C) (ψ : FaithfulTracialState C)
    (hx : ∀ j, HasStandardSemicircleMoments ψ.positiveMap.toLinearMap (X j))
    (g : Monoid.CoprodI (haarFactorGroup G J)) :
    star (jointHaarRepresentation k X ψ hx g) = jointHaarRepresentation k X ψ hx g⁻¹ := by
  change star (jointHaarUnitaryRepresentation k X ψ hx g : C) =
    (jointHaarUnitaryRepresentation k X ψ hx g⁻¹ : C)
  rw [map_inv, ← Unitary.star_eq_inv]
  rfl

theorem jointHaarOrbit_inner [DecidableEq G]
    [DecidableEq (Monoid.CoprodI (haarFactorGroup G J))]
    (k : reducedGroupAlgebra G →⋆ₐ[ℂ] C) (X : J → C) (ψ : FaithfulTracialState C)
    (hk : ∀ b, ψ.positiveMap (k b) = canonicalTrace G b)
    (hx : ∀ j, HasStandardSemicircleMoments ψ.positiveMap.toLinearMap (X j))
    (hf : FreeFactorFamily (fun a =>
      (indexedFamilyFactorAlgebra k.range X a).toSubalgebra) ψ.positiveMap.toLinearMap)
    (g h : Monoid.CoprodI (haarFactorGroup G J)) :
    inner ℂ (jointHaarOrbit k X ψ hx g) (jointHaarOrbit k X ψ hx h) =
      if g = h then 1 else 0 := by
  rw [jointHaarOrbit, jointHaarOrbit, traceHilbertInclusion_inner,
    jointHaarRepresentation_star, ← map_mul]
  simpa only [inv_mul_eq_one] using
    (jointHaarRepresentation_trace k X ψ hk hx hf (g⁻¹ * h))

theorem jointHaarOrbit_orthonormal
    (k : reducedGroupAlgebra G →⋆ₐ[ℂ] C) (X : J → C) (ψ : FaithfulTracialState C)
    (hk : ∀ b, ψ.positiveMap (k b) = canonicalTrace G b)
    (hx : ∀ j, HasStandardSemicircleMoments ψ.positiveMap.toLinearMap (X j))
    (hf : FreeFactorFamily (fun a =>
      (indexedFamilyFactorAlgebra k.range X a).toSubalgebra) ψ.positiveMap.toLinearMap) :
    Orthonormal ℂ (jointHaarOrbit k X ψ hx) := by
  classical
  exact orthonormal_iff_ite.mpr (jointHaarOrbit_inner k X ψ hk hx hf)

theorem jointHaarOrbit_shift
    (k : reducedGroupAlgebra G →⋆ₐ[ℂ] C) (X : J → C) (ψ : FaithfulTracialState C)
    (hx : ∀ j, HasStandardSemicircleMoments ψ.positiveMap.toLinearMap (X j))
    (g h : Monoid.CoprodI (haarFactorGroup G J)) :
    traceHilbertRepresentation ψ (jointHaarRepresentation k X ψ hx g)
      (jointHaarOrbit k X ψ hx h) = jointHaarOrbit k X ψ hx (g * h) := by
  simpa only [jointHaarOrbit, map_mul] using
    (traceHilbertRepresentation_inclusion ψ
      (jointHaarRepresentation k X ψ hx g) (jointHaarRepresentation k X ψ hx h))

theorem jointHaarOrbit_one
    (k : reducedGroupAlgebra G →⋆ₐ[ℂ] C) (X : J → C) (ψ : FaithfulTracialState C)
    (hx : ∀ j, HasStandardSemicircleMoments ψ.positiveMap.toLinearMap (X j)) :
    jointHaarOrbit k X ψ hx 1 = traceHilbertInclusion (faithfulTraceOfState ψ) 1 :=
  congrArg (traceHilbertInclusion (faithfulTraceOfState ψ))
    (map_one (jointHaarRepresentation k X ψ hx))

noncomputable def jointHaarOrbitClosedSpan
    (k : reducedGroupAlgebra G →⋆ₐ[ℂ] C) (X : J → C) (ψ : FaithfulTracialState C)
    (hx : ∀ j, HasStandardSemicircleMoments ψ.positiveMap.toLinearMap (X j)) :
    Submodule ℂ (TraceHilbert (faithfulTraceOfState ψ)) :=
  (Submodule.span ℂ (Set.range (jointHaarOrbit k X ψ hx))).topologicalClosure

theorem jointHaarOrbit_mem_closedSpan
    (k : reducedGroupAlgebra G →⋆ₐ[ℂ] C) (X : J → C) (ψ : FaithfulTracialState C)
    (hx : ∀ j, HasStandardSemicircleMoments ψ.positiveMap.toLinearMap (X j))
    (g : Monoid.CoprodI (haarFactorGroup G J)) :
    jointHaarOrbit k X ψ hx g ∈ jointHaarOrbitClosedSpan k X ψ hx :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self g))

theorem jointHaarOrbitClosedSpan_isClosed
    (k : reducedGroupAlgebra G →⋆ₐ[ℂ] C) (X : J → C) (ψ : FaithfulTracialState C)
    (hx : ∀ j, HasStandardSemicircleMoments ψ.positiveMap.toLinearMap (X j)) :
    IsClosed (jointHaarOrbitClosedSpan k X ψ hx : Set (TraceHilbert (faithfulTraceOfState ψ))) :=
  Submodule.isClosed_topologicalClosure _

theorem jointHaarOrbitClosedSpan_invariant
    (k : reducedGroupAlgebra G →⋆ₐ[ℂ] C) (X : J → C) (ψ : FaithfulTracialState C)
    (hx : ∀ j, HasStandardSemicircleMoments ψ.positiveMap.toLinearMap (X j))
    (g : Monoid.CoprodI (haarFactorGroup G J)) :
    ∀ ξ ∈ jointHaarOrbitClosedSpan k X ψ hx,
      traceHilbertRepresentation ψ (jointHaarRepresentation k X ψ hx g) ξ ∈
        jointHaarOrbitClosedSpan k X ψ hx := by
  change (Submodule.span ℂ (Set.range (jointHaarOrbit k X ψ hx))).topologicalClosure ≤
    (jointHaarOrbitClosedSpan k X ψ hx).comap
      (traceHilbertRepresentation ψ (jointHaarRepresentation k X ψ hx g)).toLinearMap
  apply Submodule.topologicalClosure_minimal
  · apply Submodule.span_le.mpr
    rintro _ ⟨h, rfl⟩
    change traceHilbertRepresentation ψ (jointHaarRepresentation k X ψ hx g)
      (jointHaarOrbit k X ψ hx h) ∈ jointHaarOrbitClosedSpan k X ψ hx
    rw [jointHaarOrbit_shift]
    exact jointHaarOrbit_mem_closedSpan k X ψ hx _
  · exact (jointHaarOrbitClosedSpan_isClosed k X ψ hx).preimage
      (traceHilbertRepresentation ψ (jointHaarRepresentation k X ψ hx g)).continuous

end CStarAbsorption
