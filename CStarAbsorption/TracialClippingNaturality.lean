import CStarAbsorption.TracialSelfAdjointClipping

/-! Functional-calculus clipping commutes with star homomorphisms. -/
namespace CStarAbsorption
open scoped ComplexOrder
variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

theorem starAlgHom_posPart (f : A →⋆ₐ[ℂ] B) (x : A) (hx : IsSelfAdjoint x) :
    f x⁺ = (f x)⁺ := by
  simp only [CFC.posPart_def]
  exact NonUnitalStarAlgHomClass.map_cfcₙ f (fun t : ℝ => t⁺) x
    (ha := hx) (hφa := hx.map f)

theorem starAlgHom_positiveClip (f : A →⋆ₐ[ℂ] B) (r : ℝ) (x : A)
    (hx : IsSelfAdjoint x) : f (positiveClip r x) = positiveClip r (f x) := by
  have hs : IsSelfAdjoint (algebraMap ℝ A r) :=
    (show IsSelfAdjoint r from by simp [IsSelfAdjoint]).algebraMap A
  have hscalar : ∀ t : ℝ, f (algebraMap ℝ A t) = algebraMap ℝ B t :=
    fun t => (f.restrictScalars ℝ).commutes t
  simp only [positiveClip, map_sub, starAlgHom_posPart f _
    (hs.sub (CFC.posPart_nonneg x).isSelfAdjoint), hscalar,
    starAlgHom_posPart f x hx]

theorem starAlgHom_selfAdjointClip (f : A →⋆ₐ[ℂ] B) (r : ℝ) (x : A)
    (hx : IsSelfAdjoint x) : f (selfAdjointClip r x) = selfAdjointClip r (f x) := by
  have hs : IsSelfAdjoint (algebraMap ℝ A r) :=
    (show IsSelfAdjoint r from by simp [IsSelfAdjoint]).algebraMap A
  have hscalar : ∀ t : ℝ, f (algebraMap ℝ A t) = algebraMap ℝ B t :=
    fun t => (f.restrictScalars ℝ).commutes t
  simp only [selfAdjointClip, map_sub, starAlgHom_positiveClip f _ _ (hx.add hs),
    map_add, hscalar]

end CStarAbsorption
