import CStarAbsorption.SemicircleHaarCoordinate
import CStarAbsorption.ConcreteFactors

/-! Haar characters in the continuous functional calculus of the semicircular operator. -/
namespace CStarAbsorption
open MeasureTheory

noncomputable def semicircleHaarCharacter (n : ℤ) : C(ℝ, ℂ) :=
  ⟨fun x => fourier n (semicircleHaarCoordinate x),
    (fourier n).continuous.comp semicircleHaarCoordinate_continuous⟩

noncomputable def semicircularHaarOperator (G : Type*) [One G] (n : ℤ) :
    ListHilbert G →L[ℂ] ListHilbert G :=
  semicircularComplexCalculus G
    ((semicircleHaarCharacter n).restrict (Set.Icc (-2 : ℝ) 2))

theorem semicircleHaarCharacter_zero : semicircleHaarCharacter 0 = 1 := by
  ext x
  exact fourier_zero

theorem semicircleHaarCharacter_add (m n : ℤ) :
    semicircleHaarCharacter (m + n) = semicircleHaarCharacter m * semicircleHaarCharacter n := by
  ext x
  exact fourier_add

theorem semicircleHaarCharacter_neg (n : ℤ) :
    semicircleHaarCharacter (-n) = star (semicircleHaarCharacter n) := by
  ext x
  exact fourier_neg

theorem semicircularHaarOperator_zero (G : Type*) [One G] :
    semicircularHaarOperator G 0 = 1 := by
  unfold semicircularHaarOperator
  rw [semicircleHaarCharacter_zero]
  have h : (1 : C(ℝ, ℂ)).restrict (Set.Icc (-2 : ℝ) 2) = 1 := by
    ext x
    rfl
  rw [h, map_one]

theorem semicircularHaarOperator_add (G : Type*) [One G] (m n : ℤ) :
    semicircularHaarOperator G (m + n) =
      semicircularHaarOperator G m * semicircularHaarOperator G n := by
  unfold semicircularHaarOperator
  rw [semicircleHaarCharacter_add]
  have h : (semicircleHaarCharacter m * semicircleHaarCharacter n).restrict
      (Set.Icc (-2 : ℝ) 2) =
      (semicircleHaarCharacter m).restrict (Set.Icc (-2 : ℝ) 2) *
      (semicircleHaarCharacter n).restrict (Set.Icc (-2 : ℝ) 2) := by
    ext x
    rfl
  rw [h, map_mul]

theorem semicircularHaarOperator_neg (G : Type*) [One G] (n : ℤ) :
    semicircularHaarOperator G (-n) = star (semicircularHaarOperator G n) := by
  unfold semicircularHaarOperator
  rw [semicircleHaarCharacter_neg]
  have h : (star (semicircleHaarCharacter n)).restrict (Set.Icc (-2 : ℝ) 2) =
      star ((semicircleHaarCharacter n).restrict (Set.Icc (-2 : ℝ) 2)) := by
    ext x
    rfl
  rw [h, map_star]

theorem semicircularHaarOperator_unitary (G : Type*) [One G] (n : ℤ) :
    star (semicircularHaarOperator G n) * semicircularHaarOperator G n = 1 ∧
      semicircularHaarOperator G n * star (semicircularHaarOperator G n) = 1 := by
  rw [← semicircularHaarOperator_neg, ← semicircularHaarOperator_add,
    ← semicircularHaarOperator_add, neg_add_cancel, add_neg_cancel,
    semicircularHaarOperator_zero]
  exact ⟨rfl, rfl⟩

theorem semicircularHaarOperator_vacuum (G : Type*) [Group G] (n : ℤ) :
    vacuumFunctional (semicircularHaarOperator G n) = if n = 0 then 1 else 0 := by
  unfold semicircularHaarOperator
  rw [semicircularComplexCalculus_vacuum_restrict]
  exact semicircleHaarCoordinate_fourier_integral n

theorem semicircularHaarOperator_mem_extension (G : Type*) [Group G] (n : ℤ) :
    semicircularHaarOperator G n ∈ extensionAlgebra G :=
  semicircularComplexCalculus_mem_extension G _

noncomputable def semicircularHaarUnitary (G : Type*) [One G] :
    unitary (ListHilbert G →L[ℂ] ListHilbert G) :=
  ⟨semicircularHaarOperator G 1, semicircularHaarOperator_unitary G 1⟩

noncomputable def semicircularHaarRepresentation (G : Type*) [One G] :
    Multiplicative ℤ →* unitary (ListHilbert G →L[ℂ] ListHilbert G) where
  toFun n := ⟨semicircularHaarOperator G n.toAdd, semicircularHaarOperator_unitary G n.toAdd⟩
  map_one' := Subtype.ext (semicircularHaarOperator_zero G)
  map_mul' m n := Subtype.ext (semicircularHaarOperator_add G m.toAdd n.toAdd)

theorem semicircularHaarUnitary_zpow (G : Type*) [One G] (n : ℤ) :
    ((semicircularHaarUnitary G) ^ n : unitary (ListHilbert G →L[ℂ] ListHilbert G)) =
      semicircularHaarRepresentation G (Multiplicative.ofAdd n) := by
  have h := (semicircularHaarRepresentation G).map_zpow (Multiplicative.ofAdd (1 : ℤ)) n
  simpa [semicircularHaarRepresentation, semicircularHaarUnitary] using h.symm

theorem semicircularHaarUnitary_vacuum_zpow (G : Type*) [Group G] (n : ℤ) :
    vacuumFunctional
      (((semicircularHaarUnitary G) ^ n : unitary (ListHilbert G →L[ℂ] ListHilbert G)) :
        ListHilbert G →L[ℂ] ListHilbert G) = if n = 0 then 1 else 0 := by
  rw [semicircularHaarUnitary_zpow]
  exact semicircularHaarOperator_vacuum G n

theorem semicircularHaarOperator_gram (G : Type*) [Group G] (m n : ℤ) :
    vacuumFunctional (star (semicircularHaarOperator G m) * semicircularHaarOperator G n) =
      if m = n then 1 else 0 := by
  rw [← semicircularHaarOperator_neg, ← semicircularHaarOperator_add,
    semicircularHaarOperator_vacuum]
  have h : -m + n = 0 ↔ m = n := by omega
  simp only [h]

end CStarAbsorption
