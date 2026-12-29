import CStarAbsorption.StandardSemicircleCalculus
import CStarAbsorption.SemicircularHaarUnitary

/-! Haar characters derived from actual standard semicircular variables. -/
namespace CStarAbsorption
open scoped ComplexOrder CStarAlgebra
variable {C : Type*} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]

noncomputable def standardSemicircleRealCalculus (ψ : FaithfulTracialState C) (x : C)
    (hx : HasStandardSemicircleMoments ψ.positiveMap.toLinearMap x) : C(ℝ, ℂ) →⋆ₐ[ℂ] C :=
  (standardSemicircleCalculus ψ x hx).comp
    ((⟨Subtype.val, continuous_subtype_val⟩ : C(SemicircleInterval, ℝ)).compStarAlgHom' ℂ ℂ)

noncomputable def standardSemicircleHaar (ψ : FaithfulTracialState C) (x : C)
    (hx : HasStandardSemicircleMoments ψ.positiveMap.toLinearMap x) (n : ℤ) : C :=
  standardSemicircleRealCalculus ψ x hx (semicircleHaarCharacter n)

theorem standardSemicircleHaar_zero (ψ : FaithfulTracialState C) (x : C)
    (hx : HasStandardSemicircleMoments ψ.positiveMap.toLinearMap x) :
    standardSemicircleHaar ψ x hx 0 = 1 :=
  (congrArg (standardSemicircleRealCalculus ψ x hx) semicircleHaarCharacter_zero).trans
    (map_one _)

theorem standardSemicircleHaar_add (ψ : FaithfulTracialState C) (x : C)
    (hx : HasStandardSemicircleMoments ψ.positiveMap.toLinearMap x) (m n : ℤ) :
    standardSemicircleHaar ψ x hx (m + n) =
      standardSemicircleHaar ψ x hx m * standardSemicircleHaar ψ x hx n :=
  (congrArg (standardSemicircleRealCalculus ψ x hx) (semicircleHaarCharacter_add m n)).trans
    (map_mul _ _ _)

theorem standardSemicircleHaar_neg (ψ : FaithfulTracialState C) (x : C)
    (hx : HasStandardSemicircleMoments ψ.positiveMap.toLinearMap x) (n : ℤ) :
    standardSemicircleHaar ψ x hx (-n) = star (standardSemicircleHaar ψ x hx n) :=
  (congrArg (standardSemicircleRealCalculus ψ x hx) (semicircleHaarCharacter_neg n)).trans
    (map_star _ _)

theorem standardSemicircleHaar_unitary (ψ : FaithfulTracialState C) (x : C)
    (hx : HasStandardSemicircleMoments ψ.positiveMap.toLinearMap x) (n : ℤ) :
    star (standardSemicircleHaar ψ x hx n) * standardSemicircleHaar ψ x hx n = 1 ∧
      standardSemicircleHaar ψ x hx n * star (standardSemicircleHaar ψ x hx n) = 1 := by
  simp only [← standardSemicircleHaar_neg, ← standardSemicircleHaar_add,
    neg_add_cancel, add_neg_cancel, standardSemicircleHaar_zero, and_self]

theorem standardSemicircleHaar_state (ψ : FaithfulTracialState C) (x : C)
    (hx : HasStandardSemicircleMoments ψ.positiveMap.toLinearMap x) (n : ℤ) :
    ψ.positiveMap (standardSemicircleHaar ψ x hx n) = if n = 0 then 1 else 0 :=
  (standardSemicircleCalculus_state ψ x hx
    ((semicircleHaarCharacter n).restrict (Set.Icc (-2 : ℝ) 2))).trans
      ((semicircularComplexCalculus_vacuum Unit _).symm.trans
        (semicircularHaarOperator_vacuum Unit n))

noncomputable def standardSemicircleHaarRepresentation (ψ : FaithfulTracialState C) (x : C)
    (hx : HasStandardSemicircleMoments ψ.positiveMap.toLinearMap x) :
    Multiplicative ℤ →* unitary C where
  toFun n := ⟨standardSemicircleHaar ψ x hx n.toAdd,
    standardSemicircleHaar_unitary ψ x hx n.toAdd⟩
  map_one' := Subtype.ext (standardSemicircleHaar_zero ψ x hx)
  map_mul' m n := Subtype.ext (standardSemicircleHaar_add ψ x hx m.toAdd n.toAdd)

noncomputable def standardSemicircleHaarUnitary (ψ : FaithfulTracialState C) (x : C)
    (hx : HasStandardSemicircleMoments ψ.positiveMap.toLinearMap x) : unitary C :=
  standardSemicircleHaarRepresentation ψ x hx (Multiplicative.ofAdd 1)

theorem standardSemicircleHaarUnitary_zpow (ψ : FaithfulTracialState C) (x : C)
    (hx : HasStandardSemicircleMoments ψ.positiveMap.toLinearMap x) (n : ℤ) :
    standardSemicircleHaarUnitary ψ x hx ^ n =
      standardSemicircleHaarRepresentation ψ x hx (Multiplicative.ofAdd n) := by
  simpa [standardSemicircleHaarUnitary, standardSemicircleHaarRepresentation] using
    ((standardSemicircleHaarRepresentation ψ x hx).map_zpow (Multiplicative.ofAdd 1) n).symm

theorem standardSemicircleHaarUnitary_state_zpow (ψ : FaithfulTracialState C) (x : C)
    (hx : HasStandardSemicircleMoments ψ.positiveMap.toLinearMap x) (n : ℤ) :
    ψ.positiveMap ((standardSemicircleHaarUnitary ψ x hx ^ n : unitary C) : C) =
      if n = 0 then 1 else 0 :=
  (congrArg (fun u : unitary C => ψ.positiveMap (u : C))
    (standardSemicircleHaarUnitary_zpow ψ x hx n)).trans
      (standardSemicircleHaar_state ψ x hx n)

theorem standardSemicircleHaar_mem_elemental (ψ : FaithfulTracialState C) (x : C)
    (hx : HasStandardSemicircleMoments ψ.positiveMap.toLinearMap x) (n : ℤ) :
    standardSemicircleHaar ψ x hx n ∈ StarAlgebra.elemental ℂ x := by
  simpa only [standardSemicircleCalculus_coordinate] using
    semicircleHom_range_le_elemental (standardSemicircleCalculus ψ x hx)
      (show standardSemicircleHaar ψ x hx n ∈ (standardSemicircleCalculus ψ x hx).range from
        ⟨(semicircleHaarCharacter n).restrict (Set.Icc (-2 : ℝ) 2), rfl⟩)

theorem standardSemicircleHaarUnitary_mem_elemental (ψ : FaithfulTracialState C) (x : C)
    (hx : HasStandardSemicircleMoments ψ.positiveMap.toLinearMap x) :
    (standardSemicircleHaarUnitary ψ x hx : C) ∈ StarAlgebra.elemental ℂ x :=
  standardSemicircleHaar_mem_elemental ψ x hx 1

theorem centeredReducedWord_mono_factors {A I : Type*} [Ring A] [Algebra ℂ A]
    {S T : I → Subalgebra ℂ A} {φ : A →ₗ[ℂ] ℂ} (h : ∀ i, S i ≤ T i)
    {j : Option I} {a : A} (ha : CenteredReducedWord S φ j a) :
    CenteredReducedWord T φ j a := by
  induction ha with
  | nil => exact .nil
  | cons i a ha hc hx hj ih => exact .cons i a (h i ha) hc ih hj

theorem freeFactorFamily_mono_factors {A I : Type*} [Ring A] [Algebra ℂ A]
    {S T : I → Subalgebra ℂ A} {φ : A →ₗ[ℂ] ℂ} (h : ∀ i, S i ≤ T i)
    (hf : FreeFactorFamily T φ) : FreeFactorFamily S φ :=
  fun i a ha => hf i a (centeredReducedWord_mono_factors h ha)

theorem standardSemicircleHaarUnitary_elemental_le (ψ : FaithfulTracialState C) (x : C)
    (hx : HasStandardSemicircleMoments ψ.positiveMap.toLinearMap x) :
    StarAlgebra.elemental ℂ (standardSemicircleHaarUnitary ψ x hx : C) ≤
      StarAlgebra.elemental ℂ x :=
  StarAlgebra.elemental.le_of_mem (StarAlgebra.elemental.isClosed ℂ x)
    (standardSemicircleHaarUnitary_mem_elemental ψ x hx)

end CStarAbsorption
